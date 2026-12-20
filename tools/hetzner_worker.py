"""One Hetzner verifier slot. Run with python3 -I; see docs/hetzner-worker.md."""
import argparse
import base64
import errno
import hashlib
import http.client
import json
import os
from pathlib import Path
import random
import re
import secrets
import selectors
import signal
import socket
import ssl
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request

FILE = re.compile(r"(proofs|reductions|statements)/([A-Za-z0-9_.'-]{1,200})\.lean")
DIGEST = re.compile("[0-9a-f]{64}")
LIMIT = 1_900_000
REQUEST_SECONDS = 20
# Allow a full request, signing, verdict delivery and clock slack.
RENEW_MARGIN = REQUEST_SECONDS * 2 + 15
STOP = threading.Event()


class Fault(Exception):
    """Retryable infrastructure failure. Never a contributor rejection."""


class Refused(Exception):
    """The service rejected this slot's credentials."""


class Busy(Fault):
    """A temporary lease request failure with an optional server backoff."""

    def __init__(self, delay):
        super().__init__("lease request temporarily unavailable")
        self.delay = delay


def lease_backoff(error):
    # 503 also carries the coordinator's explicit pool_stopped refusal.
    # Only retry recognizable overloads. Unknown or invalid replies stop work.
    if error.code not in (408, 429, 502, 503, 504):
        return None
    header = error.headers.get("Retry-After") if error.headers else None
    if header is not None and not re.fullmatch(r"[0-9]{1,2}", header):
        return None
    if error.code == 503:
        try:
            body = error.read(1025)
            if body and (len(body) > 1024 or json.loads(body) != {"error": "temporarily_unavailable"}):
                return None
        except (ValueError, OSError, http.client.HTTPException):
            return None
        if not body and not header:
            return None
    return int(header or 0)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


class Site:
    def __init__(self, url, token):
        parsed = urllib.parse.urlsplit(url)
        local = parsed.hostname in ("localhost", "127.0.0.1", "::1")
        if (not parsed.hostname or parsed.username is not None or parsed.query or parsed.fragment
                or parsed.path not in ("", "/") or
                not (parsed.scheme == "https" or (local and parsed.scheme == "http"))):
            raise ValueError("HZ_URL must be an HTTPS origin")
        self.base = url.rstrip("/")
        self.token = token
        handlers = [urllib.request.ProxyHandler({}), NoRedirect]
        if parsed.scheme == "https":
            context = ssl.create_default_context()
            context.load_cert_chain(private_file("HZ_CLIENT_PEM"), password=b"")
            handlers.append(urllib.request.HTTPSHandler(context=context))
        self.opener = urllib.request.build_opener(*handlers)

    def request(self, path, body=None, *, binary=False, optional=False):
        headers = {}
        data = None
        if body is not None or binary or path.startswith("catalogue?"):
            headers["Authorization"] = "Bearer " + self.token
        if body is not None:
            data = json.dumps(body).encode()
            headers["Content-Type"] = "application/json"
        request = urllib.request.Request(self.base + "/api/" + path, data=data, headers=headers)
        try:
            with self.opener.open(request, timeout=REQUEST_SECONDS) as response:
                limit = LIMIT if binary else 32_768
                raw = response.read(limit + 1)
                if response.status != 200 or len(raw) > limit:
                    raise Fault("invalid response")
        except urllib.error.HTTPError as error:
            try:
                if path in ("pool/renew", "pool/verdict"):
                    delay = lease_backoff(error)
                    if delay is not None:
                        raise Busy(delay) from error
            finally:
                error.close()
            if optional and error.code == 404:
                return None
            if "Authorization" in headers and error.code in (401, 403):
                raise Refused from error
            raise Fault(f"HTTP {error.code}") from error
        if binary:
            return raw
        obj = json.loads(raw)
        if not isinstance(obj, dict):
            raise Fault("invalid JSON response")
        return obj

    def blob(self, digest):
        if not isinstance(digest, str) or not DIGEST.fullmatch(digest):
            raise Fault("invalid digest")
        raw = self.request("files/" + digest, binary=True)
        if hashlib.sha256(raw).hexdigest() != digest:
            raise Fault("incorrect blob")
        return raw


def prerequisites(path):
    """The only permitted non-Mathlib local imports follow the target's ancestry."""
    kind, stem = FILE.fullmatch(path).groups()
    while kind != "statements":
        if kind == "reductions":
            target = re.fullmatch(r"(.+)\.R[0-9]{1,2}", stem)
            if not target:
                return
            stem = target[1]
        step = re.fullmatch(r"(.+\.R[0-9]{1,2})\.H[1-4]", stem)
        kind, stem = ("reductions", step[1]) if step else ("statements", stem)
        yield f"{kind}/{stem}.lean"


def folders(root):
    for folder in ("proofs", "statements", "reductions"):
        (root / folder).mkdir()
        (root / folder).chmod(0o755)


def stage(site, job, root):
    folders(root)

    def put(path, digest):
        (root / path).write_bytes(site.blob(digest))
        (root / path).chmod(0o444)

    put(job["path"], job["sha256"])
    if job["path"].startswith("proofs/") and job["previousSha256"] is not None:
        # The server resolves this at the pinned generation. A missing field
        # must never turn a replacement into a first proof.
        put("proofs/.incumbent", job["previousSha256"])
    for path in prerequisites(job["path"]):
        query = urllib.parse.urlencode({"generation": job["generation"], "path": path})
        row = site.request("catalogue?" + query, optional=True)
        if row is None:
            # Base catalogue problems do not require a separate statement. Let
            # lint distinguish them from pending statements and unknown IDs.
            break
        if (row.get("path") != path or type(row.get("generation")) is not int
                or not 0 <= row["generation"] <= job["generation"]):
            raise Fault("catalogue mismatch")
        put(path, row["sha256"])


def sandbox_args(root, image, path, name):
    args = [
        "podman", "run", "--rm", "--name", name, "--pull=never", "--timeout=4200",
        "--network=none", "--read-only", "--read-only-tmpfs=false", "--cap-drop=ALL",
        "--user=65534:65534", "--security-opt=no-new-privileges", "--log-driver=none",
        "--pids-limit=256", "--cpus=2", "--memory=12g", "--memory-swap=12g",
        "--tmpfs=/tmp:rw,nodev,nosuid,noexec,size=4g,mode=1777",
    ]
    for folder in ("proofs", "statements", "reductions"):
        args += ["-v", f"{root / folder}:/opt/oma/{folder}:ro,Z"]
    # A full local image ID, never a tag. Nothing from the host except these
    # three private, read-only directories is supplied to the container.
    return args + [image.removeprefix("sha256:"), path]


def sandbox(root, image, path, cancelled):
    name = "oma-" + secrets.token_hex(16)
    args = sandbox_args(root, image, path, name)
    # No login tokens, proxy settings or private key paths in the child.
    env = {k: os.environ[k] for k in ("PATH", "HOME", "XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS")
           if k in os.environ}
    deadline = time.monotonic() + (90 if path == "--health" else 4220)
    data = bytearray()
    with subprocess.Popen(args, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.DEVNULL) as proc, selectors.DefaultSelector() as selector:
        try:
            selector.register(proc.stdout, selectors.EVENT_READ)
            while selector.get_map() or proc.poll() is None:
                if cancelled.is_set() or STOP.is_set() or time.monotonic() >= deadline:
                    raise Fault("check interrupted")
                for key, _ in selector.select(1):
                    chunk = os.read(key.fd, 65536)
                    if not chunk:
                        selector.unregister(key.fileobj)
                    data.extend(chunk)
                    if len(data) > 131072:
                        raise Fault("oversized checker output")
            if path == "--health":
                if proc.returncode:
                    raise Fault("container preflight failed")
                return
            return classify(proc.returncode, json.loads(data), path)
        finally:
            if proc.poll() is None:
                proc.kill()
                # Killing the client alone need not kill the container.
                subprocess.run(["podman", "rm", "-f", name], env=env, timeout=20,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def classify(code, report, path):
    if not isinstance(report, dict) or report.get("file") != path:
        raise Fault("invalid verdict")
    verdict, reason = report.get("verdict"), report.get("reason")
    if not isinstance(reason, str) or not reason.strip():
        raise Fault("invalid reason")
    if code == 0 and verdict == "accepted" and report.get("ok") is True and report.get("replayed") is True:
        return "accept", reason[:300]
    if code != 1 or verdict != "rejected":
        raise Fault("no deterministic verdict")
    prereq = report.get("missingPrerequisite")
    if prereq is not None:
        if prereq not in set(prerequisites(path)):
            raise Fault("invalid prerequisite")
        return "waiting", prereq
    # Only the compiler's explicit wall-time limit can support an operator
    # review after repeated failures. Other interruptions remain generic.
    if reason == "timeout: over 30 minutes":
        return "fault", "resource_limit:lean_timeout"
    if reason.startswith(("timeout:", "does not compile (exit ", "lint: lint took more than ")):
        raise Fault("checker interrupted")
    return "reject", reason[:300]


def sign(job, result, reason, key):
    message = json.dumps(["lts-verdict-v1", job["worker"], job["lease"], job["seq"], job["path"],
                          job["sha256"], job["generation"], job["image"], result, reason],
                         ensure_ascii=False, separators=(",", ":")).encode()
    # OpenSSL requires a seekable input for Ed25519 one-shot signing.
    with tempfile.NamedTemporaryFile() as source:
        source.write(message)
        source.flush()
        signature = subprocess.run(["openssl", "pkeyutl", "-sign", "-rawin", "-inkey", str(key),
                                    "-passin", "pass:", "-in", source.name], stdout=subprocess.PIPE,
                                   timeout=10, check=True).stdout
    if len(signature) != 64:
        raise Fault("bad signature size")
    return base64.b64encode(signature).decode("ascii")


def validate(job, worker, image):
    if (not isinstance(job, dict) or job.get("worker") != worker or job.get("image") != image
            or not re.fullmatch(r"[a-f0-9]{32,128}", job.get("lease", ""))
            or type(job.get("seq")) is not int or not 0 < job["seq"] < 2**53
            or type(job.get("generation")) is not int or not 0 <= job["generation"] < 2**53
            or type(job.get("until")) is not int or job["until"] <= time.time() * 1000
            or not FILE.fullmatch(job.get("path", "")) or not DIGEST.fullmatch(job.get("sha256", ""))):
        raise Fault("invalid or unpinned job")


def transient(error):
    if isinstance(error, urllib.error.URLError):
        error = error.reason
    return (isinstance(error, (Busy, TimeoutError, ConnectionError, http.client.IncompleteRead))
            or isinstance(error, socket.gaierror) and error.errno == socket.EAI_AGAIN
            or isinstance(error, OSError) and error.errno in (errno.ENETUNREACH, errno.EHOSTUNREACH))


class Lease:
    def __init__(self, until):
        self.offset = time.time() - time.monotonic()
        self.confirm(until)

    def confirm(self, until):
        if type(until) is not int or until <= time.time() * 1000:
            raise Fault("invalid renewal deadline")
        self.until = until / 1000
        # A backwards wall-clock adjustment must not add time to a lease.
        self.offset = max(self.offset, time.time() - time.monotonic())
        self.deadline = self.until - self.offset

    def left(self):
        return min(self.deadline - time.monotonic(), self.until - time.time())

    def _request(self, site, path, payload, finished=None):
        # A renewal needs enough time left to sign and deliver a verdict.
        # A signed verdict only needs one request plus clock slack.
        margin = RENEW_MARGIN if finished is not None else REQUEST_SECONDS + 5
        for backoff in (1, 3, 7, None):
            if STOP.is_set() or self.left() <= margin:
                raise Fault("lease request cancelled")
            try:
                reply = site.request(path, payload)
            except Exception as error:
                if backoff is None or not transient(error):
                    raise
                delay = max(backoff, error.delay if isinstance(error, Busy) else 0)
                if STOP.is_set() or self.left() <= delay + margin:
                    raise Fault("lease request cancelled") from error
                if finished is not None and finished.wait(delay):
                    # The check completed under the previous confirmed lease.
                    return
                if finished is None and STOP.wait(delay):
                    raise Fault("verdict delivery cancelled") from error
                continue
            if reply.get("ok") is not True:
                raise Fault("lease request refused")
            return reply

    def renew(self, site, ref, finished):
        reply = self._request(site, "pool/renew", ref, finished)
        if reply is not None:
            if self.left() <= 0:
                raise Fault("lease expired during renewal")
            self.confirm(reply.get("until"))

    def deliver(self, site, payload):
        # Resend the identical signed payload on ambiguous delivery. The service
        # deduplicates by lease and signature even if it committed the first POST.
        self._request(site, "pool/verdict", payload)


def cycle(site, worker, image, key, *, renewal=120):
    job = site.request("pool/claim", {})["job"]
    if job is None:
        return False
    validate(job, worker, image)
    lease = Lease(job["until"])
    ref = {"seq": job["seq"], "lease": job["lease"]}
    finished, lost = threading.Event(), threading.Event()

    def renew():
        while not finished.wait(max(0, min(renewal, lease.left() - RENEW_MARGIN))):
            try:
                lease.renew(site, ref, finished)
            except Exception:
                lost.set()
                return

    thread = threading.Thread(target=renew, daemon=True)
    thread.start()
    try:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            stage(site, job, root)
            if not lost.is_set() and not STOP.is_set():
                result, reason = sandbox(root, image, job["path"], lost)
    except Refused:
        raise
    except Exception as error:
        # Never include the API response, private paths or compiler logs.
        print(f"receipt {job['seq']} check failed ({type(error).__name__})", file=sys.stderr)
        result, reason = "fault", "checker infrastructure failure"
    finally:
        finished.set()
        thread.join()
    if STOP.is_set() or lost.is_set() or lease.left() <= RENEW_MARGIN:
        site.request("pool/release", ref)
        return True
    payload = {**ref, "result": result, "reason": reason, "signature": sign(job, result, reason, key)}
    lease.deliver(site, payload)
    print(f"receipt {job['seq']} {result}", flush=True)
    if result == "fault":
        # A broken local installation must not consume the queue at claim speed.
        STOP.wait(15)
    return True


def private_file(name):
    file = Path(os.environ[name])
    if file.is_symlink() or not file.is_file() or file.stat().st_mode & 0o077:
        raise ValueError(f"{name} must be a private file")
    return file


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--once", action="store_true")
    args = parser.parse_args()
    worker, image = os.environ["HZ_WORKER"], os.environ["HZ_IMAGE"]
    token = private_file("HZ_TOKEN_FILE").read_text().strip()
    if not worker or not re.fullmatch("sha256:[0-9a-f]{64}", image) or not token:
        raise ValueError("expected worker, immutable image ID and token")
    site = Site(os.environ["HZ_URL"], token)
    key = private_file("HZ_KEY_FILE")
    signal.signal(signal.SIGTERM, lambda *_: STOP.set())
    signal.signal(signal.SIGINT, lambda *_: STOP.set())
    with tempfile.TemporaryDirectory() as work:
        folders(Path(work))
        sandbox(Path(work), image, "--health", STOP)
    failures = 0
    while not STOP.is_set():
        try:
            busy = cycle(site, worker, image, key)
            if args.once:
                return 0
            failures = 0
            if not busy:
                STOP.wait(random.uniform(3, 8))
        except Refused:
            print("worker credentials refused", file=sys.stderr)
            return 2
        except Exception as error:
            print(f"cycle failed ({type(error).__name__})", file=sys.stderr)
            if args.once:
                return 1
            failures = min(failures + 1, 7)
            STOP.wait(random.uniform(1, 2**failures))
    return 0


if __name__ == "__main__":
    sys.exit(main())
