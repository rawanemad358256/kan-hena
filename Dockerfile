FROM python:3.12-slim

ENV PYTHONUNBUFFERED=1 PYTHONDONTWRITEBYTECODE=1 PORT=8000 DATA_DIR=/app/data
WORKDIR /app
COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt
COPY app.py .
RUN mkdir -p /app/data
EXPOSE 8000
CMD ["sh", "-c", "gunicorn --workers 1 --threads 8 --timeout 60 --bind 0.0.0.0:${PORT} app:app"]
