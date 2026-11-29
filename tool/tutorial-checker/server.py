"""Loopback service for temporary proof copies. Caddy supplies public HTTPS."""
from collections import deque
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import socket
import threading
import time

ORIGIN = "https://salmon-meadow-0d05c8710.5.azurestaticapps.net"
HERE = Path(__file__).resolve().parent
SOURCES = set(json.loads((HERE / "paths.json").read_text()))
SLOT = threading.BoundedSemaphore(1)
RECENT = deque()
LOCK = threading.Lock()
def compile_copy(path, code):
    mode = "rocq" if path.endswith(".v") else "tutorials"
    try:
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as sock:
            sock.settimeout(43)
            sock.connect("/run/atlas-private-" + mode + ".sock")
            sock.sendall(json.dumps({"path":path,"code":code},ensure_ascii=False).encode())
            sock.shutdown(socket.SHUT_WR)
            with sock.makefile("rb") as response:
                result = json.loads(response.read(120000))
            if not isinstance(result.get("ok"), bool):
                raise ValueError("Compiler response incomplete")
            return 200, result
    except (OSError, ValueError):
        return 503, {"message":"The compiler did not answer. Your browser draft is retained."}

class Handler(BaseHTTPRequestHandler):
    def reply(self, status, body=None):
        payload = b"" if body is None else json.dumps(body).encode()
        self.send_response(status)
        self.send_header("Access-Control-Allow-Origin", ORIGIN)
        self.send_header("Access-Control-Allow-Methods", "POST, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_OPTIONS(self):
        self.reply(204 if self.path == "/tutorial/check" else 404)

    def do_POST(self):
        if self.path != "/tutorial/check":
            return self.reply(404)
        if self.headers.get("Origin") != ORIGIN:
            return self.reply(403)
        try:
            length = int(self.headers.get("Content-Length", "0"))
            if not 0 < length <= 480000:
                return self.reply(413)
            request = json.loads(self.rfile.read(length))
            path, code = request["path"], request["code"]
            if not isinstance(path, str) or path not in SOURCES or not isinstance(code, str) or not code.strip():
                return self.reply(422, {"message": "Select a published file and enter some code."})
            code.encode("utf-8")
        except (ValueError, KeyError, TypeError, RecursionError):
            return self.reply(400)
        with LOCK:
            now = time.monotonic()
            while RECENT and RECENT[0] < now - 60:
                RECENT.popleft()
            if len(RECENT) >= 60 or not SLOT.acquire(blocking=False):
                return self.reply(429, {"message": "The checker is busy. Try again shortly."})
            RECENT.append(now)
        try:
            self.reply(*compile_copy(path, code))
        finally:
            SLOT.release()

if __name__ == "__main__":
    ThreadingHTTPServer(("127.0.0.1", 8478), Handler).serve_forever()
