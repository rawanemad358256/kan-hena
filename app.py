#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
كان هنا — خريطة الحكايات.
تطبيق Flask واحد + SQLite. كل حاجة في ملف واحد عشان يسهل نشره.
"""

import hashlib
import hmac
import html
import os
import re
import secrets
import sqlite3
import time
from datetime import datetime, timedelta, timezone

from flask import Flask, g, jsonify, redirect, request

APP_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.environ.get("DATA_DIR") or os.path.join(APP_DIR, "data")
os.makedirs(DATA_DIR, exist_ok=True)
DB_PATH = os.environ.get("DB_PATH") or os.path.join(DATA_DIR, "kan_hena.db")

MAX_TEXT = 300
MIN_TEXT = 3
MAX_PER_HOUR = 6
MAX_PER_DAY = 25
REPORT_MAX_PER_HOUR = 20
REPORTS_TO_HIDE = 3
MAX_PINS = 500
COORD_DECIMALS = 3  # ~110 متر: المكان بيبقى تقريبي مش عنوان

KINDS = {
    "first": ("أول مرة", "🌱"),
    "food": ("أكل", "🍽️"),
    "laugh": ("ضحك", "😂"),
    "hurt": ("وجع", "💔"),
    "words": ("كلام", "💬"),
}

MOODS = {
    "happy": ("مبسوط", "😄", "#F2B455"),   # عنبري
    "love": ("حب", "🤍", "#E59AA6"),       # بمبي هادي
    "miss": ("مشتاق", "🥺", "#A78BFA"),    # بنفسجي فاتح
    "sad": ("زعلان", "😔", "#6FA8DC"),     # أزرق سماوي
    "calm": ("مرتاح", "😌", "#4FD1C5"),    # تركواز
    "proud": ("فخور", "🌟", "#F0C15C"),    # ذهبي
    "nervous": ("متوتر", "😬", "#D9A47A"), # بيج دافي
}

# كلمات مش هينفع تتنشر على الخريطة
BAD_WORDS = [
    # سباب قوية (مش كلمات عادية زي "كلب" أو "حمار" عشان مايمنعش حكايات حقيقية)
    "كس", "كسم", "كسمك", "كسمه", "كسها", "كسه", "شرموط", "شرموطه", "شراميط",
    "عرص", "عرصه", "خول", "خولات", "زب", "زبي", "زبر", "طيز", "نيك", "نياك",
    "متناك", "منيوك", "ناك", "قحب", "قحبه", "قحاب", "لبوه", "لبوي", "لبوا",
    "خرا", "خري", "خريه", "يلعن", "لعنه", "ابن الكلب", "ابن الشرموطه",
    "fuck", "fucking", "shit", "bitch", "bastard", "asshole", "porn", "nigger",
]

AR_DIACRITICS = re.compile(r"[\u0610-\u061A\u064B-\u065F\u0670\u06D6-\u06ED\u0640]")
NON_WORD = re.compile(r"[^\w\u0600-\u06FF]+", re.UNICODE)
REPEATS = re.compile(r"(.)\1{2,}")


def _normalize_ar(text: str) -> str:
    t = text.lower()
    t = AR_DIACRITICS.sub("", t)
    t = (t.replace("أ", "ا").replace("إ", "ا").replace("آ", "ا")
          .replace("ى", "ي").replace("ة", "ه").replace("ؤ", "و").replace("ئ", "ي")
          .replace("گ", "ك").replace("ڤ", "ف"))
    t = REPEATS.sub(r"\1\1", t)
    return t


def _squash(text: str) -> str:
    """يشيل أي حاجة مش حرف/رقم، عشان يمسك الكلام المكتوب بمسافات أو رموز."""
    return NON_WORD.sub("", _normalize_ar(text))


CLITIC_PREFIX = ("وال", "بال", "كال", "لل", "ال", "و", "ف", "ب", "ل", "ك")
CLITIC_SUFFIX = ("ها", "هم", "ه", "ك", "ي", "ين", "ات", "ون")


def _bad_forms():
    out = set()
    for w in BAD_WORDS:
        n = _squash(w)
        if n:
            out.add(n)
    return out


BAD_FORMS = _bad_forms()
# كلمات طويلة (4 حروف وأكثر) بنمسكها كمان لو مكتوبة وسط الكلام أو بمسافات
BAD_LONG = {w for w in BAD_FORMS if len(w) >= 4}


def is_clean(text: str) -> bool:
    norm = _normalize_ar(text)
    tokens = set()
    for tok in NON_WORD.split(norm):
        if not tok:
            continue
        tokens.add(tok)
        for p in CLITIC_PREFIX:
            if tok.startswith(p) and len(tok) > len(p) + 1:
                tokens.add(tok[len(p):])
        for suf in CLITIC_SUFFIX:
            if tok.endswith(suf) and len(tok) > len(suf) + 1:
                tokens.add(tok[: -len(suf)])
    if tokens & BAD_FORMS:
        return False

    squashed = _squash(text)
    for word in BAD_LONG:
        if word in squashed:
            return False

    # لو الكلام مكتوب حرف حرف (ك س م) بنشيك على الكل من غير مسافات
    single_letters = sum(1 for tok in NON_WORD.split(norm) if len(tok) == 1)
    if single_letters >= 3:
        for word in BAD_FORMS:
            if word and word in squashed:
                return False
    return True


app = Flask(__name__)
OWNER_PASSWORD = os.environ.get("OWNER_PASSWORD", "rawan2026")
OWNER_COOKIE = "kan_owner"

app.config["JSON_AS_ASCII"] = False
app.json.ensure_ascii = False


# ---------------------------------------------------------------- قاعدة البيانات
SCHEMA = """
CREATE TABLE IF NOT EXISTS memories (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    lat REAL NOT NULL,
    lon REAL NOT NULL,
    text TEXT NOT NULL,
    kind TEXT NOT NULL,
    mood TEXT NOT NULL,
    created_at TEXT NOT NULL,
    author TEXT NOT NULL DEFAULT '',
    anon INTEGER NOT NULL DEFAULT 1,
    ip_hash TEXT NOT NULL,
    reports INTEGER NOT NULL DEFAULT 0,
    hidden INTEGER NOT NULL DEFAULT 0
);
CREATE INDEX IF NOT EXISTS idx_memories_visible ON memories(hidden, id DESC);

CREATE TABLE IF NOT EXISTS rate (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    ip_hash TEXT NOT NULL,
    action TEXT NOT NULL,
    ts REAL NOT NULL
);
CREATE INDEX IF NOT EXISTS idx_rate_lookup ON rate(ip_hash, action, ts);

CREATE TABLE IF NOT EXISTS meta (
    key TEXT PRIMARY KEY,
    value TEXT NOT NULL
);
"""


def db() -> sqlite3.Connection:
    if "db" not in g:
        conn = sqlite3.connect(DB_PATH, timeout=15)
        conn.row_factory = sqlite3.Row
        conn.execute("PRAGMA journal_mode=WAL")
        conn.execute("PRAGMA synchronous=NORMAL")
        conn.execute("PRAGMA busy_timeout=15000")
        g.db = conn
    return g.db


@app.teardown_appcontext
def close_db(_exc):
    conn = g.pop("db", None)
    if conn is not None:
        conn.close()


def init_db() -> None:
    conn = sqlite3.connect(DB_PATH, timeout=15)
    conn.executescript(SCHEMA)
    cols = {row[1] for row in conn.execute("PRAGMA table_info(memories)")}
    if "author" not in cols:
        conn.execute("ALTER TABLE memories ADD COLUMN author TEXT NOT NULL DEFAULT ''")
    if "anon" not in cols:
        conn.execute("ALTER TABLE memories ADD COLUMN anon INTEGER NOT NULL DEFAULT 1")
    row = conn.execute("SELECT value FROM meta WHERE key='salt'").fetchone()
    if row is None:
        conn.execute("INSERT INTO meta(key, value) VALUES('salt', ?)", (secrets.token_hex(16),))
    conn.commit()
    conn.close()


def salt() -> str:
    row = db().execute("SELECT value FROM meta WHERE key='salt'").fetchone()
    return row["value"] if row else "kan-hena"


def client_key() -> str:
    """بصمة مبهمة للجهاز (IP + متصفح) عشان الحد اليومي، من غير ما نخزن الـ IP."""
    fwd = request.headers.get("X-Forwarded-For", "")
    ip = fwd.split(",")[0].strip() if fwd else (request.remote_addr or "?")
    ua = request.headers.get("User-Agent", "")[:140]
    raw = f"{salt()}|{ip}|{ua}"
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()[:32]


def count_recent(key: str, action: str, window_seconds: int) -> int:
    since = time.time() - window_seconds
    row = db().execute(
        "SELECT COUNT(*) AS n FROM rate WHERE ip_hash=? AND action=? AND ts>=?",
        (key, action, since),
    ).fetchone()
    return int(row["n"])


def note_action(key: str, action: str) -> None:
    conn = db()
    conn.execute("INSERT INTO rate(ip_hash, action, ts) VALUES(?,?,?)", (key, action, time.time()))
    conn.commit()


def cleanup_rate() -> None:
    conn = db()
    conn.execute("DELETE FROM rate WHERE ts < ?", (time.time() - 7 * 86400,))
    conn.commit()


def round_coord(value: float, lo: float, hi: float) -> float:
    if value < lo or value > hi:
        raise ValueError("خارج الحدود")
    return round(value, COORD_DECIMALS)


def memory_json(row) -> dict:
    kind_label, kind_emoji = KINDS.get(row["kind"], ("حكاية", "✨"))
    mood_label, mood_emoji, mood_color = MOODS.get(row["mood"], ("حاسة", "🤍", "#C4633F"))
    return {
        "id": row["id"],
        "lat": row["lat"],
        "lon": row["lon"],
        "text": row["text"],
        "kind": row["kind"],
        "kind_label": kind_label,
        "kind_emoji": kind_emoji,
        "mood": row["mood"],
        "mood_label": mood_label,
        "mood_emoji": mood_emoji,
        "mood_color": mood_color,
        "created_at": row["created_at"],
        "author": row["author"] or "",
        "anon": bool(row["anon"]),
    }


# ---------------------------------------------------------------- الـ API
@app.get("/api/memories")
def api_memories():
    limit = min(int(request.args.get("limit", MAX_PINS)), MAX_PINS)
    rows = db().execute(
        "SELECT * FROM memories WHERE hidden=0 ORDER BY id DESC LIMIT ?", (limit,)
    ).fetchall()
    return jsonify({"count": len(rows), "memories": [memory_json(r) for r in rows]})


@app.get("/api/memories/<int:memory_id>")
def api_memory(memory_id: int):
    row = db().execute("SELECT * FROM memories WHERE id=? AND hidden=0", (memory_id,)).fetchone()
    if row is None:
        return jsonify({"error": "الحكاية دي مش موجودة خلاص."}), 404
    return jsonify({"memory": memory_json(row)})


@app.get("/api/random")
def api_random():
    row = db().execute(
        "SELECT * FROM memories WHERE hidden=0 ORDER BY RANDOM() LIMIT 1"
    ).fetchone()
    if row is None:
        return jsonify({"error": "لسه مفيش حكايات على الخريطة. يبقى إنت أول حد يحكي 🤍"}), 404
    return jsonify({"memory": memory_json(row)})


@app.post("/api/memories")
def api_add_memory():
    data = request.get_json(silent=True) or {}

    text = re.sub(r"\s+", " ", str(data.get("text", ""))).strip()
    kind = str(data.get("kind", "")).strip()
    mood = str(data.get("mood", "")).strip()

    try:
        lat = round_coord(float(data.get("lat")), -90.0, 90.0)
        lon = round_coord(float(data.get("lon")), -180.0, 180.0)
    except (TypeError, ValueError):
        return jsonify({"error": "معلش، مش عارفين المكان ده. جرّب تدوس على الخريطة تاني."}), 400

    if len(text) < MIN_TEXT:
        return jsonify({"error": "اكتب حاجة صغيرة كمان، سطر واحد يكفي 🤍"}), 400
    if len(text) > MAX_TEXT:
        return jsonify({"error": f"الحكاية طويلة شوية. خلّيها في حدود {MAX_TEXT} حرف."}), 400
    if kind not in KINDS:
        return jsonify({"error": "اختار نوع الحكاية الأول."}), 400
    if mood not in MOODS:
        return jsonify({"error": "اختار إحساس الحكاية الأول."}), 400
    if not is_clean(text):
        return jsonify({"error": "معلش، الكلام ده مش هينفع ينزل على الخريطة. جرّب تكتبه بطريقة تانية 🤍"}), 400

    anon = data.get("anon", True)
    anon = True if anon is None else bool(anon)
    author = re.sub(r"\s+", " ", str(data.get("author", ""))).strip()
    if not anon:
        if len(author) < 2:
            return jsonify({"error": "اكتب اسمك، أو اختار «من غير اسم» وننزلها مجهولة 🤍"}), 400
        if len(author) > 30:
            return jsonify({"error": "الاسم طويل شوية، خلّيه أقصر من كده."}), 400
        if not is_clean(author):
            return jsonify({"error": "الاسم ده مش هينفع، جرّب اسم تاني 🤍"}), 400
    else:
        author = ""

    key = client_key()
    if count_recent(key, "post", 3600) >= MAX_PER_HOUR:
        return jsonify({"error": "استنى شوية يا صاحبي 🤍 إنت كتبت حكايات كتير في وقت قصير. جرّب تاني بعد نص ساعة."}), 429
    if count_recent(key, "post", 86400) >= MAX_PER_DAY:
        return jsonify({"error": "وصلت لحد الحكايات النهارده. نستناك بكرة تكمل 🤍"}), 429

    created = datetime.now(timezone.utc).isoformat(timespec="seconds")
    conn = db()
    cur = conn.execute(
        "INSERT INTO memories(lat, lon, text, kind, mood, created_at, author, anon, ip_hash)"
        " VALUES(?,?,?,?,?,?,?,?,?)",
        (lat, lon, text, kind, mood, created, author, 0 if not anon else 1, key),
    )
    conn.commit()
    note_action(key, "post")
    if secrets.randbelow(20) == 0:
        cleanup_rate()

    row = conn.execute("SELECT * FROM memories WHERE id=?", (cur.lastrowid,)).fetchone()
    return jsonify({"ok": True, "memory": memory_json(row)}), 201


@app.post("/api/memories/<int:memory_id>/report")
def api_report(memory_id: int):
    key = client_key()
    if count_recent(key, "report", 3600) >= REPORT_MAX_PER_HOUR:
        return jsonify({"error": "شكرًا ليك، بس خد نفس وارجع بعد شوية 🤍"}), 429

    conn = db()
    row = conn.execute("SELECT id, reports FROM memories WHERE id=?", (memory_id,)).fetchone()
    if row is None:
        return jsonify({"error": "الحكاية دي مش موجودة خلاص."}), 404

    conn.execute("UPDATE memories SET reports = reports + 1 WHERE id=?", (memory_id,))
    conn.execute(
        "UPDATE memories SET hidden = 1 WHERE id=? AND reports >= ?", (memory_id, REPORTS_TO_HIDE)
    )
    conn.commit()
    note_action(key, "report")
    return jsonify({"ok": True, "message": "وصلتنا. شكرًا إنك ساعدتنا نخلي المكان نضيف 🤍"})


@app.get("/api/stats")
def api_stats():
    row = db().execute("SELECT COUNT(*) AS n FROM memories WHERE hidden=0").fetchone()
    return jsonify({"memories": int(row["n"])})


@app.get("/favicon.ico")
def favicon():
    svg = (
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">'
        '<rect width="64" height="64" rx="16" fill="#FBF2E4"/>'
        '<circle cx="32" cy="30" r="14" fill="#C05F3C"/>'
        '<circle cx="32" cy="30" r="6" fill="#FBF2E4"/>'
        '<path d="M32 52l-8-12h16z" fill="#C05F3C"/>'
        "</svg>"
    )
    return svg, 200, {"Content-Type": "image/svg+xml", "Cache-Control": "public, max-age=86400"}


@app.get("/healthz")
def healthz():
    return jsonify({"ok": True})



OWNER_PAGE = r"""<!DOCTYPE html>
<html lang="ar-EG" dir="rtl">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="robots" content="noindex">
<meta name="theme-color" content="#FBF2E4">
<title>كان هنا — من ورا الكواليس</title>
<link rel="icon" href="/favicon.ico" type="image/svg+xml">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Baloo+Bhaijaan+2:wght@400;600;800&display=swap" rel="stylesheet">
<style>
  :root{--bg:#FBF2E4;--panel:#FFFBF3;--panel-2:#F4E6D0;--ink:#2B211A;--ink-soft:#6E5F52;
    --line:rgba(43,33,26,.12);--clay:#C05F3C;--teal:#1E6B67;--gold:#E6B24C}
  *{box-sizing:border-box}
  body{margin:0;background:var(--bg);color:var(--ink);
    font-family:"Baloo Bhaijaan 2",system-ui,-apple-system,"Segoe UI",sans-serif;line-height:1.6}
  .wrap{max-width:640px;margin:0 auto;padding:22px 16px 60px}
  h1{font-size:24px;margin:0 0 4px;font-weight:800}
  h1 span{color:var(--clay)}
  .sub{color:var(--ink-soft);font-size:13.5px;margin:0 0 20px}
  .card{background:var(--panel);border:1px solid var(--line);border-radius:20px;padding:16px;
    margin-bottom:16px;box-shadow:0 8px 24px rgba(43,33,26,.07)}
  .card h2{font-size:16px;margin:0 0 12px;font-weight:800;display:flex;align-items:center;gap:8px}
  .card h2 small{font-weight:600;font-size:12px;color:var(--ink-soft)}
  .row{border-top:1px solid var(--line);padding:12px 0;display:flex;gap:12px;align-items:flex-start}
  .row:first-of-type{border-top:0;padding-top:0}
  .row .body{flex:1;min-width:0}
  .row .txt{margin:0 0 4px;font-size:15px;word-break:break-word}
  .meta{font-size:11.5px;color:var(--ink-soft)}
  .flag{color:#A44E2F;font-weight:800}
  .del{background:#FBE9E3;color:#A44E2F;border:1px solid #F0CFC4;border-radius:12px;
    padding:8px 13px;font-family:inherit;font-size:13px;font-weight:800;cursor:pointer;flex:0 0 auto}
  .del:active{transform:scale(.96)}
  label{display:block;font-size:13px;font-weight:800;margin:12px 0 6px}
  input[type=password],input[type=text],textarea{width:100%;border-radius:14px;border:1.5px solid var(--line);
    background:#fff;padding:12px 14px;font-family:inherit;font-size:15px;color:var(--ink)}
  textarea{min-height:150px;resize:vertical;line-height:1.7}
  .btn{background:linear-gradient(145deg,var(--clay),#A44E2F);color:#fff;border:0;border-radius:16px;
    padding:13px 20px;font-family:inherit;font-size:15.5px;font-weight:800;cursor:pointer;width:100%;
    margin-top:14px}
  .btn.ghost{background:var(--panel-2);color:var(--ink-soft);box-shadow:none}
  .note{font-size:12.5px;color:var(--ink-soft);margin:10px 0 0}
  .flash{background:#EAF5F2;border:1px solid #BFE0D8;color:#1E6B67;border-radius:14px;
    padding:11px 14px;font-size:13.5px;font-weight:700;margin-bottom:16px}
  .flash.bad{background:#FBEAE4;border-color:#F0CFC4;color:#A44E2F}
  .top{display:flex;align-items:center;gap:10px;margin-bottom:16px}
  .top .spacer{flex:1}
  .logout{background:var(--panel-2);border:0;border-radius:12px;padding:8px 14px;font-family:inherit;
    font-size:13px;font-weight:800;color:var(--ink-soft);cursor:pointer}
  .foot{text-align:center;font-size:11.5px;color:var(--ink-soft);opacity:.7;margin-top:24px;direction:ltr}
  a{color:var(--teal)}
</style>
</head>
<body>
<div class="wrap">
  <div class="top">
    <div>
      <h1>كان <span>هنا</span></h1>
      <p class="sub">من ورا الكواليس — كل حاجة بإيدك 🤍</p>
    </div>
    <div class="spacer"></div>
    __LOGOUT__
  </div>
  __BODY__
  <div class="foot">© 2026 Rawan Emad</div>
</div>
</body>
</html>
"""

# ---------------------------------------------------------------- كلام الصفحة
DEFAULT_COPY = {
    "tagline": "حكايات على الخريطة",
    "intro": [
        "خريطة مش بتاعة أماكن… خريطة بتاعة حكايات.",
        "كل حتة في البلد دي شافت حاجة: أول مرة تركب المترو لوحده، أول لقمة كشري بعد يوم طويل، ضحكة على السلم، دمعة في المحطة، كلمة حد قالها ومشيت.",
        "هنا بتحط حكايتك على المكان اللي حصلت فيه، وتقرا حكايات اللي عدّوا قبلك. عشان تعرف إنك مش أول واحد حصل له حاجة في المكان ده.",
        "دوس على الخريطة في أي حتة، اكتب سطرين، وخلاص 🤍",
    ],
}


def get_meta(key: str, default: str = "") -> str:
    row = db().execute("SELECT value FROM meta WHERE key=?", (key,)).fetchone()
    return row["value"] if row else default


def set_meta(key: str, value: str) -> None:
    conn = db()
    conn.execute(
        "INSERT INTO meta(key, value) VALUES(?, ?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
        (key, value),
    )
    conn.commit()


def site_copy() -> dict:
    tagline = get_meta("tagline", "").strip() or DEFAULT_COPY["tagline"]
    raw = get_meta("intro", "")
    intro = [ln.strip() for ln in raw.split("\n") if ln.strip()] or DEFAULT_COPY["intro"]
    return {"tagline": tagline, "intro": intro}


# ---------------------------------------------------------------- صاحبة المكان
def owner_token() -> str:
    return hmac.new(salt().encode("utf-8"), b"kan-hena-owner", hashlib.sha256).hexdigest()


def is_owner() -> bool:
    return hmac.compare_digest(request.cookies.get(OWNER_COOKIE, ""), owner_token())


def _when(iso: str) -> str:
    try:
        dt = datetime.fromisoformat(iso)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        try:
            from zoneinfo import ZoneInfo
            dt = dt.astimezone(ZoneInfo("Africa/Cairo"))
        except Exception:
            dt = dt.astimezone(timezone(timedelta(hours=2)))
        return dt.strftime("%d/%m %H:%M")
    except Exception:
        return iso


def _owner_row(row) -> str:
    kind_label, kind_emoji = KINDS.get(row["kind"], ("حكاية", "✨"))
    mood_label, mood_emoji, _color = MOODS.get(row["mood"], ("—", "🤍", "#ccc"))
    who = row["author"] or "مجهول"
    rep = int(row["reports"])
    flag = ' · <span class="flag">بلاغات: %d</span>' % rep if rep else ""
    return (
        '<div class="row"><div class="body">'
        '<p class="txt">' + html.escape(row["text"]) + '</p>'
        '<div class="meta">' + kind_emoji + " " + html.escape(kind_label)
        + " · " + mood_emoji + " " + html.escape(mood_label)
        + " · " + html.escape(who) + " · " + _when(row["created_at"]) + flag + "</div></div>"
        '<form method="post" action="/owner/delete" '
        'onsubmit="return confirm(\'متأكدة تمسحي الحكاية دي؟ مش هترجع تاني.\')">'
        '<input type="hidden" name="id" value="' + str(row["id"]) + '">'
        '<button class="del" type="submit">امسح</button></form></div>'
    )


def owner_html(message: str = "", bad: bool = False) -> str:
    if not is_owner():
        body = (
            '<div class="card"><h2>الدخول</h2>'
            '<form method="post" action="/owner/login">'
            '<label for="pw">الباسورد</label>'
            '<input id="pw" name="password" type="password" autocomplete="current-password" autofocus>'
            '<button class="btn" type="submit">دخول</button></form>'
            '<p class="note">الباسورد ده بتاعك إنتِ بس. لو نسيته، قوليلي وأنا أظبطه.</p></div>'
        )
        logout = ""
    else:
        conn = db()
        reported = conn.execute(
            "SELECT * FROM memories WHERE reports > 0 ORDER BY reports DESC, id DESC LIMIT 50"
        ).fetchall()
        latest = conn.execute("SELECT * FROM memories ORDER BY id DESC LIMIT 80").fetchall()
        cp = site_copy()

        rep_block = ""
        if reported:
            rep_block = (
                '<div class="card"><h2>حكايات اتبلغ عنها <small>' + str(len(reported)) + '</small></h2>'
                + "".join(_owner_row(r) for r in reported) + "</div>"
            )
        else:
            rep_block = (
                '<div class="card"><h2>حكايات اتبلغ عنها</h2>'
                '<p class="note">مفيش بلاغات لحد دلوقتي. نضيفة 🤍</p></div>'
            )

        if latest:
            list_block = "".join(_owner_row(r) for r in latest)
        else:
            list_block = '<p class="note">لسه مفيش حكايات على الخريطة.</p>'

        body = (
            rep_block
            + '<div class="card"><h2>آخر الحكايات <small>' + str(len(latest)) + '</small></h2>'
            + list_block + "</div>"
            + '<div class="card"><h2>كلام الصفحة</h2>'
            '<form method="post" action="/owner/copy">'
            '<label for="tag">الجملة اللي تحت الاسم</label>'
            '<input id="tag" name="tagline" type="text" value="' + html.escape(cp["tagline"]) + '" maxlength="60">'
            '<label for="intro">كلام صفحة «إيه ده بالظبط؟» — كل سطر بيطلع فقرة</label>'
            '<textarea id="intro" name="intro">' + html.escape("\n".join(cp["intro"])) + "</textarea>"
            '<button class="btn" type="submit">احفظ الكلام</button></form>'
            '<p class="note">التغيير بيظهر على الموقع على طول.</p></div>'
        )
        logout = '<form method="post" action="/owner/logout"><button class="logout" type="submit">اخرج</button></form>'

    flash = ""
    if message:
        flash = '<div class="flash' + (" bad" if bad else "") + '">' + html.escape(message) + "</div>"
    return (OWNER_PAGE
            .replace("__LOGOUT__", logout)
            .replace("__BODY__", flash + body))


# ---------------------------------------------------------------- الصفحة
PAGE = r"""<!DOCTYPE html>
<html lang="ar-EG" dir="rtl" data-theme="night">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, maximum-scale=1, viewport-fit=cover">
<meta name="theme-color" content="#0B1226">
<title>كان هنا — حكايات على الخريطة</title>
<meta name="description" content="خريطة مليانة حكايات. حطّ حكايتك على المكان اللي حصلت فيه، واقرا حكايات اللي عدّوا قبلك.">
<link rel="icon" href="/favicon.ico" type="image/svg+xml">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Baloo+Bhaijaan+2:wght@400;600;800&display=swap" rel="stylesheet">
<link rel="stylesheet" href="https://unpkg.com/leaflet@1.9.4/dist/leaflet.css">
<style>
  :root{
    --bg:#FBF2E4; --bg-2:#F4E6D0; --panel:#FFFBF3; --panel-soft:#F7EBD8;
    --ink:#2B211A; --ink-soft:#6E5F52; --line:rgba(43,33,26,.10);
    --clay:#C05F3C; --clay-2:#A44E2F; --teal:#1E6B67; --gold:#E6B24C;
    --glow:.45; --shadow:0 10px 30px rgba(43,33,26,.16);
    --tile-filter:none; --sky:#E7DDCB;
  }
  html[data-theme="night"]{
    --bg:#0B1226; --bg-2:#0F1A33; --panel:#16213C; --panel-soft:#1C2A49;
    --ink:#F6EFE4; --ink-soft:#A7B3CC; --line:rgba(246,239,228,.13);
    --clay:#E8975C; --clay-2:#D2734A; --teal:#4FD1C5; --gold:#F2B455;
    --glow:.85; --shadow:0 14px 38px rgba(4,8,20,.6);
    --tile-filter:invert(1) hue-rotate(190deg) brightness(.78) contrast(.95) saturate(.55);
    --sky:#080E1E;
  }
  *{box-sizing:border-box;-webkit-tap-highlight-color:transparent}
  html,body{margin:0;height:100%;overflow:hidden;background:var(--bg);color:var(--ink);
    font-family:"Baloo Bhaijaan 2",system-ui,-apple-system,"Segoe UI",sans-serif;
    transition:background .35s ease,color .35s ease}
  button{font-family:inherit;cursor:pointer;border:0;background:none;color:inherit}
  #map{position:fixed;inset:0;z-index:0;background:var(--sky)}
  .leaflet-container{font-family:inherit;background:var(--sky)}
  .leaflet-tile-pane{filter:var(--tile-filter);transition:filter .35s ease}
  .leaflet-control-zoom a{border-radius:12px!important;color:#2B211A!important;font-weight:700}
  .leaflet-top.leaflet-right{top:84px;right:12px}
  .leaflet-bottom.leaflet-right{bottom:74px}
  .leaflet-control-attribution{font-size:10px;background:rgba(255,251,243,.82)!important;
    color:#2B211A!important;border-radius:8px 0 0 0}
  .leaflet-control-attribution a{color:#1E6B67!important}

  /* ============ الشريط العلوي ============ */
  .topbar{position:fixed;top:calc(10px + env(safe-area-inset-top));inset-inline:12px;z-index:600;
    display:flex;align-items:center;gap:8px;padding:10px 14px;border-radius:22px;
    background:linear-gradient(180deg,rgba(255,251,243,.96),rgba(255,251,243,.88));
    box-shadow:var(--shadow);border:1px solid var(--line)}
  html[data-theme="night"] .topbar{background:linear-gradient(180deg,rgba(33,26,22,.97),rgba(33,26,22,.9))}
  .brand{display:flex;flex-direction:column;line-height:1.12;flex:1;min-width:0}
  .brand b{font-size:22px;font-weight:800;letter-spacing:-.2px}
  .brand b i{font-style:normal;color:var(--clay)}
  .brand span{font-size:11.5px;color:var(--ink-soft);font-weight:600;margin-top:2px}
  .round-btn{height:38px;min-width:38px;padding:0 11px;border-radius:19px;background:var(--panel-soft);
    display:grid;place-items:center;font-size:13px;font-weight:800;flex:0 0 auto;
    transition:transform .15s ease,background .2s}
  .round-btn:active{transform:scale(.92)}

  .counter{position:fixed;bottom:calc(96px + env(safe-area-inset-bottom));inset-inline:0;z-index:520;
    display:flex;justify-content:center;pointer-events:none}
  .counter span{background:var(--panel);border:1px solid var(--line);padding:6px 14px;border-radius:999px;
    font-size:12.5px;color:var(--ink-soft);font-weight:700;box-shadow:0 4px 14px rgba(0,0,0,.12)}

  .credit{position:fixed;bottom:calc(72px + env(safe-area-inset-bottom));inset-inline-start:14px;
    z-index:519;font-size:10px;font-weight:600;color:var(--ink-soft);opacity:.62;
    direction:ltr;letter-spacing:.2px;pointer-events:none}
  .bottombar{position:fixed;bottom:calc(12px + env(safe-area-inset-bottom));inset-inline:12px;z-index:600;
    display:flex;gap:10px}
  .btn{border-radius:20px;padding:16px 18px;font-size:16.5px;font-weight:800;
    transition:transform .12s ease,box-shadow .2s}
  .btn:active{transform:scale(.97)}
  .btn-primary{flex:1;color:#fff;
    background:linear-gradient(145deg,var(--clay),var(--clay-2));
    box-shadow:0 10px 26px rgba(192,95,60,.4)}
  .btn-ghost{background:var(--panel);color:var(--ink);box-shadow:var(--shadow);
    border:1px solid var(--line);font-size:15px}

  .hint{position:fixed;top:calc(84px + env(safe-area-inset-top));inset-inline:12px;z-index:610;
    background:linear-gradient(145deg,var(--teal),#175551);color:#fff;border-radius:18px;
    padding:12px 14px;font-size:13.5px;font-weight:700;display:none;align-items:center;gap:10px;
    box-shadow:0 10px 24px rgba(30,107,103,.34)}
  .hint.show{display:flex;animation:pop .28s ease}
  .hint p{margin:0;flex:1;line-height:1.45}
  .hint button{background:rgba(255,255,255,.22);border-radius:12px;padding:8px 13px;font-size:12.5px;
    font-weight:800;color:#fff;flex:0 0 auto}

  .empty{position:fixed;top:calc(96px + env(safe-area-inset-top));inset-inline:16px;z-index:540;
    background:var(--panel);border-radius:22px;padding:16px 18px;box-shadow:var(--shadow);
    border:1px solid var(--line);display:none}
  .empty.show{display:block;animation:pop .34s ease}
  .empty p{margin:0;font-size:14.5px;line-height:1.6}
  .empty small{display:block;margin-top:6px;font-size:12.5px;color:var(--ink-soft)}

  /* ============ الشيت ============ */
  .overlay{position:fixed;inset:0;background:rgba(20,16,16,.42);z-index:800;opacity:0;
    pointer-events:none;transition:opacity .26s ease}
  .overlay.open{opacity:1;pointer-events:auto}
  .sheet{position:fixed;bottom:0;inset-inline:0;z-index:900;background:var(--bg);
    border-radius:28px 28px 0 0;padding:8px 18px calc(24px + env(safe-area-inset-bottom));
    box-shadow:0 -14px 44px rgba(0,0,0,.28);transform:translateY(115%);
    transition:transform .34s cubic-bezier(.16,1,.3,1);max-height:86vh;overflow-y:auto;
    -webkit-overflow-scrolling:touch;will-change:transform}
  .sheet.open{transform:translateY(0)}
  .handle{width:46px;height:5px;border-radius:999px;background:var(--line);margin:6px auto 14px}
  .sheet-close{position:absolute;top:10px;inset-inline-start:14px;background:var(--panel-soft);
    border-radius:999px;padding:7px 14px;font-size:12.5px;font-weight:800;color:var(--ink-soft)}
  .sheet h2{margin:0 0 6px;font-size:20px;font-weight:800}
  .sheet p.lead{margin:0 0 14px;font-size:14.5px;line-height:1.7;color:var(--ink-soft)}

  .card-top{display:flex;align-items:center;gap:8px;margin-bottom:10px}
  .tagchip{background:var(--panel-soft);border-radius:999px;padding:5px 11px;font-size:12.5px;
    font-weight:800}
  .ago{font-size:12.5px;color:var(--ink-soft);margin-inline-start:auto;font-weight:700}
  .mem-text{margin:0 0 12px;font-size:18.5px;line-height:1.8;font-weight:600;
    white-space:pre-wrap;word-break:break-word}
  .author{display:flex;align-items:center;gap:8px;margin-bottom:12px}
  .avatar{width:28px;height:28px;border-radius:50%;display:grid;place-items:center;
    background:var(--panel-soft);font-size:13px;font-weight:800;color:var(--ink-soft);
    border:1px solid var(--line)}
  .author-name{font-size:13px;font-weight:700;color:var(--ink-soft)}
  .card-bottom{display:flex;align-items:center;gap:10px;flex-wrap:wrap}
  .card-foot{display:flex;justify-content:flex-end;margin-top:2px}
  .mood-pill{border-radius:999px;padding:6px 13px;font-size:13px;font-weight:800;color:#fff;
    box-shadow:0 4px 12px rgba(0,0,0,.14)}
  .nearby{font-size:12.5px;color:var(--ink-soft);font-weight:600}
  .link{font-size:12.5px;color:var(--ink-soft);text-decoration:underline;padding:6px 2px;font-weight:700}
  .place-note{font-size:11.5px;color:var(--ink-soft);margin-top:10px;display:flex;gap:6px;
    align-items:flex-start;line-height:1.55}

  textarea{width:100%;min-height:92px;border-radius:18px;border:1.5px solid var(--line);
    background:var(--panel);padding:14px;font-family:inherit;font-size:16px;line-height:1.65;
    resize:vertical;color:var(--ink)}
  textarea:focus{outline:2px solid rgba(192,95,60,.35);border-color:var(--clay)}
  input[type=text]{width:100%;border-radius:16px;border:1.5px solid var(--line);background:var(--panel);
    padding:12px 14px;font-family:inherit;font-size:15.5px;color:var(--ink);margin-bottom:12px}
  input[type=text]:focus{outline:2px solid rgba(192,95,60,.35);border-color:var(--clay)}
  .count-row{display:flex;justify-content:space-between;font-size:11.5px;color:var(--ink-soft);
    margin:6px 2px 16px;font-weight:700}
  .label{font-size:13px;font-weight:800;margin:0 2px 8px;display:flex;align-items:center;gap:6px}
  .label small{font-weight:600;color:var(--ink-soft);font-size:11.5px}
  .chips{display:flex;flex-wrap:wrap;gap:8px;margin-bottom:14px}
  .chip{border-radius:999px;padding:8px 13px;font-size:13.5px;font-weight:700;background:var(--panel);
    border:1.5px solid var(--line);transition:transform .12s ease,background .18s,color .18s}
  .chip:active{transform:scale(.95)}
  .chip.on{background:var(--ink);color:var(--bg);border-color:var(--ink)}
  .submit{width:100%;border-radius:20px;padding:17px;font-size:17px;font-weight:800;color:#fff;
    background:linear-gradient(145deg,var(--clay),var(--clay-2));
    box-shadow:0 10px 26px rgba(192,95,60,.34);transition:transform .12s,opacity .2s}
  .submit:active{transform:scale(.98)}
  .submit:disabled{opacity:.45;box-shadow:none}
  .cancel{width:100%;margin-top:10px;padding:12px;font-size:14px;color:var(--ink-soft);font-weight:700}

  #toast{position:fixed;left:50%;bottom:calc(150px + env(safe-area-inset-bottom));
    transform:translate(-50%,20px);z-index:1000;background:var(--ink);color:var(--bg);
    padding:12px 18px;border-radius:18px;font-size:13.5px;font-weight:700;max-width:88vw;
    text-align:center;line-height:1.5;opacity:0;pointer-events:none;
    transition:opacity .22s ease,transform .22s ease}
  #toast.show{opacity:1;transform:translate(-50%,0)}
  #toast.bad{background:#8E3B2B;color:#fff}

  /* ============ البينز ============ */
  .pin-wrap{background:none;border:0}
  .pin{width:38px;height:38px;border-radius:50%;background:var(--panel);
    border:2.5px solid var(--c);display:grid;place-items:center;font-size:18px;position:relative;
    box-shadow:0 0 0 3px rgba(0,0,0,.04),0 6px 18px rgba(4,8,20,.35),
               0 0 20px color-mix(in srgb, var(--c) calc(var(--glow) * 100%), transparent);
    transition:transform .2s cubic-bezier(.16,1,.3,1),box-shadow .25s}
  .pin::before{content:"";position:absolute;inset:-14px;border-radius:50%;pointer-events:none;
    background:radial-gradient(circle,color-mix(in srgb,var(--c) 55%,transparent) 0%,transparent 68%);
    opacity:.55;animation:twinkle 5.5s ease-in-out infinite;animation-delay:var(--d,0s)}
  .pin::after{content:"";position:absolute;bottom:-5px;left:50%;width:9px;height:9px;
    background:var(--panel);border-inline-end:2.5px solid var(--c);border-bottom:2.5px solid var(--c);
    transform:translateX(-50%) rotate(45deg);border-radius:0 0 2px 0}
  .pin.sel{transform:scale(1.24);animation:pinPulse 1.6s ease-in-out infinite}
  .pin-preview{width:24px;height:24px;border-radius:50%;background:var(--clay);border:3px solid #fff;
    box-shadow:0 0 0 6px rgba(192,95,60,.22),0 6px 16px rgba(192,95,60,.5);animation:bounce .5s ease}
  .breath{width:150px;height:150px;margin:-75px 0 0 -75px;border-radius:50%;pointer-events:none;
    background:radial-gradient(circle,color-mix(in srgb,var(--clay) 42%,transparent) 0%,
      color-mix(in srgb,var(--clay) 18%,transparent) 45%,transparent 72%);
    animation:breathe 2.4s ease-in-out infinite}
  .beam{position:fixed;width:16px;height:16px;border-radius:50%;z-index:850;pointer-events:none;
    background:var(--c,#C05F3C);box-shadow:0 0 20px var(--c,#C05F3C)}

  @keyframes twinkle{0%,100%{opacity:.35;transform:scale(.9)}50%{opacity:.8;transform:scale(1.06)}}
  @keyframes breathe{0%,100%{transform:scale(.75);opacity:.55}50%{transform:scale(1.12);opacity:.95}}
  @keyframes pinPulse{0%,100%{box-shadow:0 0 0 0 rgba(192,95,60,.35),0 0 20px var(--c)}
                      50%{box-shadow:0 0 0 10px rgba(192,95,60,0),0 0 26px var(--c)}}
  @keyframes bounce{0%{transform:scale(.4)}70%{transform:scale(1.15)}100%{transform:scale(1)}}
  @keyframes pop{from{opacity:0;transform:translateY(-6px)}to{opacity:1;transform:none}}
  @keyframes beamFly{0%{transform:translate(0,0) scale(.6);opacity:0}
                     25%{opacity:1}
                     100%{transform:translate(var(--dx),var(--dy)) scale(.5);opacity:0}}
  @media (prefers-reduced-motion:reduce){
    *{animation:none!important;transition-duration:.01ms!important}
  }
  @media (min-width:720px){
    .topbar,.bottombar,.hint,.empty{max-width:520px;margin-inline:auto;inset-inline:0}
    .sheet{max-width:520px;margin-inline:auto}
  }
</style>
</head>
<body>
<div id="map" aria-label="خريطة الحكايات"></div>

<header class="topbar">
  <div class="brand">
    <b>كان <i>هنا</i></b>
    <span id="taglineText">حكايات على الخريطة</span>
  </div>
  <button class="round-btn" id="themeBtn" aria-label="غيّر لون الموقع">ليل</button>
  <button class="round-btn" id="infoBtn" aria-label="إيه ده؟">؟</button>
</header>

<div class="hint" id="hint">
  <p>دوس على الخريطة على المكان اللي حصلت فيه الحكاية</p>
  <button id="cancelAdd">إلغاء</button>
</div>

<div class="empty" id="emptyBox">
  <p>لسه مفيش حكايات على الخريطة… يبقى إنت أول حد يحكي 🤍</p>
  <small>دوس على «احكي حكايتك» وابدأ.</small>
</div>

<div class="counter"><span id="counterText">بنجهّز الخريطة…</span></div>
<div class="credit">© 2026 Rawan Emad</div>

<div class="bottombar">
  <button class="btn btn-primary" id="addBtn">احكي حكايتك</button>
  <button class="btn btn-ghost" id="luckyBtn">خدني لمكان</button>
</div>

<div class="overlay" id="overlay"></div>
<div class="sheet" id="sheet" role="dialog" aria-modal="true">
  <div class="handle"></div>
  <button class="sheet-close" id="sheetClose">اقفل</button>
  <div id="sheetBody"></div>
</div>
<div id="toast"></div>

<script src="https://unpkg.com/leaflet@1.9.4/dist/leaflet.js"></script>
<script>
(function(){
  "use strict";
  var KINDS = __KINDS__;
  var MOODS = __MOODS__;
  var COPY = __COPY__;

  if (COPY && COPY.tagline) {
    document.getElementById('taglineText').textContent = COPY.tagline;
    document.title = 'كان هنا — ' + COPY.tagline;
  }

  var map = L.map('map', {zoomControl:true, attributionControl:true, worldCopyJump:true})
             .setView([26.9, 30.6], 6);
  L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png', {
    maxZoom: 19,
    attribution: 'الخريطة من <a href="https://www.openstreetmap.org/copyright" target="_blank" rel="noopener">OpenStreetMap</a>'
  }).addTo(map);

  var pins = L.layerGroup().addTo(map);
  var memories = [];
  var addMode = false;
  var picked = null;
  var previewMarker = null;
  var breathMarker = null;
  var markers = {};

  var $ = function(id){ return document.getElementById(id); };
  var sheet = $('sheet'), overlay = $('overlay'), sheetBody = $('sheetBody');

  function esc(s){
    return String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;')
                    .replace(/"/g,'&quot;').replace(/'/g,'&#39;');
  }

  // ---------------------------------------------------------- اللون
  var themeBtn = $('themeBtn');
  function applyTheme(t){
    document.documentElement.setAttribute('data-theme', t);
    themeBtn.textContent = t === 'night' ? 'نهار' : 'ليل';
    try { localStorage.setItem('kanHenaTheme', t); } catch(e) {}
    var meta = document.querySelector('meta[name=theme-color]');
    if (meta) meta.setAttribute('content', t === 'night' ? '#141010' : '#FBF2E4');
  }
  themeBtn.addEventListener('click', function(){
    applyTheme(document.documentElement.getAttribute('data-theme') === 'night' ? 'day' : 'night');
  });
  (function(){
    var saved = null;
    try { saved = localStorage.getItem('kanHenaTheme'); } catch(e) {}
    applyTheme(saved === 'day' ? 'day' : 'night');
  })();

  function timeAgo(iso){
    var t = Date.parse(iso);
    if (isNaN(t)) return '';
    var s = Math.max(1, Math.floor((Date.now() - t)/1000));
    if (s < 90) return 'حالًا';
    var m = Math.floor(s/60);
    if (m < 60) return m === 1 ? 'من دقيقة' : (m === 2 ? 'من دقيقتين' : 'من ' + m + ' دقيقة');
    var h = Math.floor(m/60);
    if (h < 24) return h === 1 ? 'من ساعة' : (h === 2 ? 'من ساعتين' : 'من ' + h + ' ساعات');
    var d = Math.floor(h/24);
    if (d < 7) return d === 1 ? 'من يوم' : (d === 2 ? 'من يومين' : 'من ' + d + ' أيام');
    if (d < 30) { var w = Math.floor(d/7); return w === 1 ? 'من أسبوع' : (w === 2 ? 'من أسبوعين' : 'من ' + w + ' أسابيع'); }
    var mo = Math.floor(d/30);
    if (mo < 12) return mo === 1 ? 'من شهر' : (mo === 2 ? 'من شهرين' : 'من ' + mo + ' شهور');
    var y = Math.floor(d/365);
    return y === 1 ? 'من سنة' : 'من ' + y + ' سنين';
  }

  function toast(msg, bad){
    var el = $('toast');
    el.textContent = msg;
    el.className = bad ? 'show bad' : 'show';
    clearTimeout(toast._t);
    toast._t = setTimeout(function(){ el.className = ''; }, bad ? 4200 : 2600);
  }

  function openSheet(html){
    sheetBody.innerHTML = html;
    sheet.classList.add('open');
    overlay.classList.add('open');
  }
  function closeSheet(){
    sheet.classList.remove('open');
    overlay.classList.remove('open');
    Object.keys(markers).forEach(function(k){
      if (markers[k]._icon) markers[k]._icon.classList.remove('sel');
      markers[k].setZIndexOffset(0);
    });
  }
  $('sheetClose').addEventListener('click', closeSheet);
  overlay.addEventListener('click', closeSheet);

  // ---------------------------------------------------------- البينز
  function pinIcon(m){
    var color = (MOODS[m.mood] || {})[2] || '#C05F3C';
    return L.divIcon({
      className: 'pin-wrap',
      html: '<div class="pin" style="--c:' + color + ';--d:' + ((m.id % 7) * 0.7) + 's">' +
            '<span>' + (m.kind_emoji || '✨') + '</span></div>',
      iconSize: [38, 38], iconAnchor: [19, 32], popupAnchor: [0, -32]
    });
  }

  function renderPins(){
    pins.clearLayers();
    markers = {};
    memories.forEach(function(m){
      var mk = L.marker([m.lat, m.lon], {icon: pinIcon(m), title: 'حكاية'});
      mk.on('click', function(e){ L.DomEvent.stopPropagation(e); openMemory(m, mk); });
      pins.addLayer(mk);
      markers[m.id] = mk;
    });
    updateCounter();
  }

  function updateCounter(){
    var n = memories.length;
    var el = $('counterText');
    if (!n) el.textContent = 'الخريطة فاضية… مستنية أول حكاية';
    else if (n === 1) el.textContent = 'فيه حكاية واحدة على الخريطة';
    else if (n === 2) el.textContent = 'فيه حكايتين على الخريطة';
    else if (n <= 10) el.textContent = 'فيه ' + n + ' حكايات على الخريطة';
    else el.textContent = 'فيه ' + n + ' حكاية على الخريطة';
    $('emptyBox').classList.toggle('show', n === 0);
  }

  function nearbyCount(m){
    var n = 0;
    memories.forEach(function(o){
      if (o.id === m.id) return;
      var dy = (o.lat - m.lat) * 111;
      var dx = (o.lon - m.lon) * 111 * Math.cos(m.lat * Math.PI/180);
      if (Math.sqrt(dx*dx + dy*dy) < 3) n++;
    });
    return n;
  }

  // ---------------------------------------------------------- الكارت
  function beamFrom(mk, color){
    if (!mk || !mk._icon || !mk._icon.firstChild) { openSheetNow(); return; }
    var r = mk._icon.firstChild.getBoundingClientRect();
    var target = {x: window.innerWidth / 2, y: window.innerHeight - 40};
    var el = document.createElement('div');
    el.className = 'beam';
    el.style.left = (r.left + r.width/2 - 8) + 'px';
    el.style.top = (r.top + r.height/2 - 8) + 'px';
    el.style.setProperty('--c', color);
    el.style.setProperty('--dx', (target.x - (r.left + r.width/2)) + 'px');
    el.style.setProperty('--dy', (target.y - (r.top + r.height/2)) + 'px');
    el.style.animation = 'beamFly .45s cubic-bezier(.4,0,.2,1) forwards';
    document.body.appendChild(el);
    setTimeout(function(){ el.remove(); }, 470);
  }
  function openSheetNow(){ /* الشيت بيتحرك لوحده */ }

  function openMemory(m, mk){
    Object.keys(markers).forEach(function(k){
      if (markers[k]._icon) markers[k]._icon.classList.remove('sel');
      markers[k].setZIndexOffset(0);
    });
    if (mk && mk._icon) { mk._icon.classList.add('sel'); mk.setZIndexOffset(1200); }

    var kind = KINDS[m.kind] || ['حكاية','✨'];
    var mood = MOODS[m.mood] || ['حاسة','🤍','#C05F3C'];
    var near = nearbyCount(m);
    var nearLine = near === 1 ? 'فيه حكاية تانية قريبة من هنا'
                 : (near > 1 ? 'فيه ' + near + ' حكايات تانية حوالين المكان ده' : '');
    var who = m.author ? esc(m.author) : 'مجهول';
    var initial = m.author ? esc(m.author.trim().charAt(0)) : '؟';

    beamFrom(mk, mood[2]);
    setTimeout(function(){
      openSheet(
        '<div class="card-top">' +
          '<span class="tagchip">' + kind[1] + ' ' + esc(kind[0]) + '</span>' +
          '<span class="ago">' + timeAgo(m.created_at) + '</span>' +
        '</div>' +
        '<p class="mem-text">' + esc(m.text) + '</p>' +
        '<div class="author"><span class="avatar">' + initial + '</span>' +
          '<span class="author-name">' + (m.author ? 'حكاية من ' + who : 'حكاية من حد مجهول') + '</span></div>' +
        '<div class="card-bottom">' +
          '<span class="mood-pill" style="background:' + mood[2] + '">' + mood[1] + ' ' + esc(mood[0]) + '</span>' +
          (nearLine ? '<span class="nearby">' + nearLine + '</span>' : '') +
        '</div>' +
        '<div class="card-foot"><button class="link" id="reportBtn">فيها حاجة غلط؟</button></div>' +
        '<div class="place-note"><span>📍</span><span>المكان تقريبي على الحي، مش العنوان بالظبط — عشان خصوصية اللي كتب.</span></div>'
      );
      $('reportBtn').addEventListener('click', function(){ reportMemory(m); });
    }, 220);
  }

  function reportMemory(m){
    if (!window.confirm('الحكاية دي فيها كلام وحش أو مش مكانها؟ هنسيبها للمراجعة.')) return;
    fetch('/api/memories/' + m.id + '/report', {method:'POST'})
      .then(function(r){ return r.json().then(function(j){ return {ok:r.ok, body:j}; }); })
      .then(function(res){
        toast(res.body.error || res.body.message || 'وصلتنا، شكرًا 🤍', !res.ok);
        if (res.ok) {
          closeSheet();
          memories = memories.filter(function(x){ return x.id !== m.id; });
          renderPins();
        }
      })
      .catch(function(){ toast('معلش، الشبكة بتقطع. جرّب تاني.', true); });
  }

  // ---------------------------------------------------------- إضافة
  function clearBreath(){
    if (breathMarker) { map.removeLayer(breathMarker); breathMarker = null; }
  }
  function drawBreath(latlng){
    clearBreath();
    breathMarker = L.marker(latlng, {
      interactive: false,
      icon: L.divIcon({className:'pin-wrap', html:'<div class="breath"></div>', iconSize:[150,150], iconAnchor:[75,75]})
    }).addTo(map);
  }

  function startAdd(){
    addMode = true;
    closeSheet();
    $('hint').classList.add('show');
    $('emptyBox').classList.remove('show');
    $('addBtn').textContent = 'اختار مكان على الخريطة…';
    map.getContainer().style.cursor = 'crosshair';
    if (previewMarker) { map.removeLayer(previewMarker); previewMarker = null; }
    picked = null;
    drawBreath(map.getCenter());
  }

  function cancelAdd(){
    addMode = false;
    $('hint').classList.remove('show');
    $('addBtn').textContent = 'احكي حكايتك';
    map.getContainer().style.cursor = '';
    if (previewMarker) { map.removeLayer(previewMarker); previewMarker = null; }
    clearBreath();
    picked = null;
  }

  $('cancelAdd').addEventListener('click', cancelAdd);
  $('addBtn').addEventListener('click', function(){
    if (addMode) { toast('دوس على الخريطة الأول عشان تختار المكان 👆'); return; }
    startAdd();
  });

  map.on('click', function(e){
    if (!addMode) { closeSheet(); return; }
    picked = {lat: e.latlng.lat, lon: e.latlng.lng};
    if (previewMarker) map.removeLayer(previewMarker);
    previewMarker = L.marker([picked.lat, picked.lon], {
      icon: L.divIcon({className:'pin-wrap', html:'<div class="pin-preview"></div>', iconSize:[24,24], iconAnchor:[12,12]})
    }).addTo(map);
    drawBreath(e.latlng);
    $('hint').classList.remove('show');
    openForm();
  });

  function openForm(){
    var kindChips = Object.keys(KINDS).map(function(k){
      return '<button class="chip" data-kind="' + k + '">' + KINDS[k][1] + ' ' + esc(KINDS[k][0]) + '</button>';
    }).join('');
    var moodChips = Object.keys(MOODS).map(function(k){
      return '<button class="chip" data-mood="' + k + '">' + MOODS[k][1] + ' ' + esc(MOODS[k][0]) + '</button>';
    }).join('');
    openSheet(
      '<h2>إيه اللي حصل هنا؟</h2>' +
      '<p class="lead">اكتب سطر أو اتنين، كأنك بتحكي لصاحبك. مفيش أسماء ولا تفاصيل تعرّف حد.</p>' +
      '<textarea id="memText" maxlength="300" placeholder="مثال: أول مرة ركبت المترو لوحدي، ووقفت أتفرج على الخريطة ربع ساعة."></textarea>' +
      '<div class="count-row"><span>سطرين يكفّوا 🤍</span><span id="charCount" dir="ltr">0 / 300</span></div>' +
      '<p class="label">نوع الحكاية</p><div class="chips" id="kindChips">' + kindChips + '</div>' +
      '<p class="label">كان إحساسك إيه؟</p><div class="chips" id="moodChips">' + moodChips + '</div>' +
      '<p class="label">الحكاية تبقى باسمك؟ <small>الاختيار ليك</small></p>' +
      '<div class="chips" id="whoChips">' +
        '<button class="chip on" data-who="anon">من غير اسم 🤍</button>' +
        '<button class="chip" data-who="named">اكتب اسمي</button>' +
      '</div>' +
      '<div id="nameWrap" style="display:none">' +
        '<input type="text" id="authorName" maxlength="30" placeholder="اسمك (مثلًا: روان)">' +
      '</div>' +
      '<button class="submit" id="submitBtn" disabled>نزّل الحكاية على الخريطة</button>' +
      '<button class="cancel" id="formCancel">سيبه دلوقتي</button>'
    );

    var state = {kind:null, mood:null, anon:true};
    var ta = $('memText'), counter = $('charCount'), submit = $('submitBtn');
    var nameWrap = $('nameWrap'), nameInput = $('authorName');

    function refresh(){
      var len = ta.value.trim().length;
      var named = !state.anon && nameInput.value.trim().length < 2;
      counter.textContent = len + ' / 300';
      counter.style.color = len > 280 ? '#A44E2F' : '';
      submit.disabled = !(len >= 3 && state.kind && state.mood) || named;
    }

    ta.addEventListener('input', refresh);
    nameInput.addEventListener('input', refresh);
    ta.focus();

    $('kindChips').addEventListener('click', function(e){
      var b = e.target.closest('[data-kind]'); if (!b) return;
      state.kind = b.getAttribute('data-kind');
      Array.prototype.forEach.call(this.children, function(c){ c.classList.toggle('on', c === b); });
      refresh();
    });
    $('moodChips').addEventListener('click', function(e){
      var b = e.target.closest('[data-mood]'); if (!b) return;
      state.mood = b.getAttribute('data-mood');
      Array.prototype.forEach.call(this.children, function(c){ c.classList.toggle('on', c === b); });
      refresh();
    });
    $('whoChips').addEventListener('click', function(e){
      var b = e.target.closest('[data-who]'); if (!b) return;
      state.anon = b.getAttribute('data-who') === 'anon';
      Array.prototype.forEach.call(this.children, function(c){ c.classList.toggle('on', c === b); });
      nameWrap.style.display = state.anon ? 'none' : 'block';
      if (!state.anon) nameInput.focus();
      refresh();
    });
    $('formCancel').addEventListener('click', function(){ closeSheet(); cancelAdd(); });

    submit.addEventListener('click', function(){
      if (!picked) { toast('اختار مكان على الخريطة الأول.', true); return; }
      submit.disabled = true;
      submit.textContent = 'بينزل الحكاية…';
      fetch('/api/memories', {
        method: 'POST',
        headers: {'Content-Type': 'application/json'},
        body: JSON.stringify({
          lat: picked.lat, lon: picked.lon, text: ta.value.trim(),
          kind: state.kind, mood: state.mood,
          anon: state.anon, author: state.anon ? '' : nameInput.value.trim()
        })
      }).then(function(r){ return r.json().then(function(j){ return {ok:r.ok, body:j}; }); })
        .then(function(res){
          if (!res.ok) {
            toast(res.body.error || 'معلش، حصلت مشكلة صغيرة. جرّب تاني.', true);
            submit.disabled = false;
            submit.textContent = 'نزّل الحكاية على الخريطة';
            return;
          }
          var m = res.body.memory;
          memories.unshift(m);
          renderPins();
          cancelAdd();
          closeSheet();
          map.flyTo([m.lat, m.lon], Math.max(map.getZoom(), 13), {duration: 1.0, easeLinearity: .25});
          toast('نزلت حكايتك 🤍 بقت جزء من المكان');
          setTimeout(function(){ openMemory(m, markers[m.id]); }, 1050);
        })
        .catch(function(){
          toast('معلش، الشبكة بتقطع. جرّب تاني.', true);
          submit.disabled = false;
          submit.textContent = 'نزّل الحكاية على الخريطة';
        });
    });
  }

  // ---------------------------------------------------------- التعريف
  $('infoBtn').addEventListener('click', function(){
    var lines = (COPY && COPY.intro && COPY.intro.length) ? COPY.intro : ['خريطة مش بتاعة أماكن… خريطة بتاعة حكايات.'];
    var body = lines.map(function(t){ return '<p class="lead">' + esc(t) + '</p>'; }).join('');
    openSheet(
      '<h2>إيه ده بالظبط؟</h2>' + body +
      '<div class="place-note"><span>🔒</span><span>المكان بيظهر تقريبي (حوالي ١٠٠ متر) عشان محدش يعرف بيتك بالظبط. ولو حكاية فيها كلام وحش، فيه زرار بلاغ وهنشيلها. ولو مش عايز اسمك، اختار «من غير اسم».</span></div>' +
      '<button class="submit" id="infoClose" style="margin-top:16px">يلا نبدأ</button>'
    );
    $('infoClose').addEventListener('click', closeSheet);
  });

  // ---------------------------------------------------------- خدني لمكان
  $('luckyBtn').addEventListener('click', function(){
    if (!memories.length) { toast('لسه مفيش حكايات. يبقى إنت أول حد يحكي 🤍'); return; }
    var m = memories[Math.floor(Math.random() * memories.length)];
    closeSheet();
    map.flyTo([m.lat, m.lon], 13.5, {duration: 1.5, easeLinearity: .22});
    setTimeout(function(){ openMemory(m, markers[m.id]); }, 1500);
  });

  // ---------------------------------------------------------- التحميل
  fetch('/api/memories').then(function(r){ return r.json(); }).then(function(data){
    memories = data.memories || [];
    renderPins();
    if (memories.length) {
      var b = L.latLngBounds(memories.map(function(m){ return [m.lat, m.lon]; }));
      map.fitBounds(b.pad(0.35), {maxZoom: 12});
    }
    var seen = null;
    try { seen = localStorage.getItem('kanHenaSeen'); } catch(e) {}
    if (!seen) {
      try { localStorage.setItem('kanHenaSeen', '1'); } catch(e) {}
      setTimeout(function(){ $('infoBtn').click(); }, 700);
    }
  }).catch(function(){
    $('counterText').textContent = 'الخريطة مش راضية تحمّل… جرّب تعمل ريفريش';
  });
})();
</script>
</body>
</html>
"""



@app.get("/owner")
def owner_page():
    msg = request.args.get("m", "")
    messages = {
        "saved": ("اتحفظ الكلام، شوفيه على الموقع 🤍", False),
        "deleted": ("الحكاية اتمسحت خلاص.", False),
        "wrong": ("الباسورد مش مظبوط، جرّبي تاني.", True),
        "many": ("محاولات كتير. استني ربع ساعة وجرّبي تاني.", True),
    }
    msg_text, bad = messages.get(msg, ("", False))
    return owner_html(msg_text, bad), 200, {"Content-Type": "text/html; charset=utf-8"}


@app.post("/owner/login")
def owner_login():
    key = client_key()
    if count_recent(key, "ownerlogin", 900) >= 10:
        return redirect("/owner?m=many")
    note_action(key, "ownerlogin")
    given = str(request.form.get("password", ""))
    if hmac.compare_digest(given, OWNER_PASSWORD):
        resp = redirect("/owner")
        resp.set_cookie(OWNER_COOKIE, owner_token(), max_age=7 * 86400, httponly=True,
                        samesite="Lax", secure=request.is_secure)
        return resp
    return redirect("/owner?m=wrong")


@app.post("/owner/logout")
def owner_logout():
    resp = redirect("/owner")
    resp.delete_cookie(OWNER_COOKIE)
    return resp


@app.post("/owner/delete")
def owner_delete():
    if not is_owner():
        return redirect("/owner")
    try:
        memory_id = int(request.form.get("id", "0"))
    except ValueError:
        return redirect("/owner")
    conn = db()
    conn.execute("DELETE FROM memories WHERE id=?", (memory_id,))
    conn.commit()
    return redirect("/owner?m=deleted")


@app.post("/owner/copy")
def owner_save_copy():
    if not is_owner():
        return redirect("/owner")
    tagline = re.sub(r"\s+", " ", str(request.form.get("tagline", ""))).strip()[:60]
    intro_raw = str(request.form.get("intro", ""))
    lines = [ln.strip() for ln in intro_raw.splitlines() if ln.strip()][:8]
    if tagline:
        set_meta("tagline", tagline)
    if lines:
        set_meta("intro", "\n".join(ln[:400] for ln in lines))
    return redirect("/owner?m=saved")


@app.get("/")
def index():
    import json as _json
    page = (
        PAGE.replace("__KINDS__", _json.dumps({k: list(v) for k, v in KINDS.items()}, ensure_ascii=False))
            .replace("__MOODS__", _json.dumps({k: list(v) for k, v in MOODS.items()}, ensure_ascii=False))
            .replace("__COPY__", _json.dumps(site_copy(), ensure_ascii=False))
    )
    return page, 200, {"Content-Type": "text/html; charset=utf-8"}


init_db()

if __name__ == "__main__":
    port = int(os.environ.get("PORT", 8000))
    app.run(host="0.0.0.0", port=port, debug=False)
