"""Shared part of the computer-science checkers (standard library only).

Each checker is run as
    python3 -I <program>.py <record.json> <answer file>
and prints exactly one line of JSON, the verdict:
    {"problem": ..., "verdict": "accepted" | "refused", "reason": ..., "value": ..., "record": ..., ...}
Exit status: 0 accepted, 1 refused, 2 the record (ours) is unusable or the checker itself failed.

The answer file is only read, never run. It must be a regular file of printable ASCII (space, tab, LF; CRLF is read
as LF); lines starting with '#' and empty lines are ignored. Size, line length, line count, CPU time, wall time and
memory are limited; every limit that is hit gives a clean "refused" verdict.
"""
import hashlib
import json
import os
import resource
import signal
import stat
import sys

VERSION = "1"


class Refuse(Exception):
    """The answer is refused; `reason` says why, `details` are added to the verdict."""

    def __init__(self, reason, **details):
        super().__init__(reason)
        self.reason = reason
        self.details = details


class _Timeout(Exception):
    pass


def _on_timeout(signum, frame):
    raise _Timeout()


def short(text, n=40):
    """A piece of the contributor's file, safe to echo: ASCII already, cut to n characters, quoted."""
    text = str(text)
    return json.dumps(text if len(text) <= n else text[:n] + "...")


def read_lines(path, max_bytes, max_line=4096, max_lines=200000):
    """([(line number, stripped text)], sha256 of the bytes read): comments and blank lines left out."""
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0) | getattr(os, "O_CLOEXEC", 0)
    try:
        fd = os.open(path, flags)
    except OSError as e:
        raise Refuse("the answer file cannot be opened (missing, a link, or not readable): %s" % e.strerror)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise Refuse("the answer is not a regular file")
        if st.st_size > max_bytes:
            raise Refuse("file too large: %d bytes, limit %d" % (st.st_size, max_bytes))
        chunks, total = [], 0
        while total <= max_bytes:
            b = os.read(fd, min(1 << 20, max_bytes + 1 - total))
            if not b:
                break
            chunks.append(b)
            total += len(b)
    finally:
        os.close(fd)
    data = b"".join(chunks)
    digest = hashlib.sha256(data).hexdigest()
    if len(data) > max_bytes:
        raise Refuse("file too large: more than %d bytes" % max_bytes)
    if not data.strip():
        raise Refuse("empty file")
    data = data.replace(b"\r\n", b"\n")
    bad = data.translate(None, bytes(range(0x20, 0x7F)) + b"\n\t")
    if bad:
        off = next(i for i, c in enumerate(data) if c == bad[0])
        raise Refuse("byte 0x%02x at offset %d: only printable ASCII, tab and line feed are allowed" % (bad[0], off))
    out = []
    for no, line in enumerate(data.decode("ascii").split("\n"), 1):
        if len(line) > max_line:
            raise Refuse("line %d is longer than %d characters" % (no, max_line))
        line = line.strip(" \t")
        if not line or line.startswith("#"):
            continue
        out.append((no, line))
        if len(out) > max_lines:
            raise Refuse("more than %d lines" % max_lines)
    if not out:
        raise Refuse("no data line in the file")
    return out, digest


def parse_int(tok, no, lo=None, hi=None, what="number", max_digits=9):
    """A plain decimal integer: optional '-', no leading zeros, no '+', at most max_digits digits."""
    neg = tok.startswith("-")
    digits = tok[1:] if neg else tok
    if not digits or len(digits) > max_digits or not digits.isdigit() or not digits.isascii() \
            or (len(digits) > 1 and digits[0] == "0") or (neg and digits == "0"):
        raise Refuse("line %d: %s %s is not a plain integer of at most %d digits" % (no, what, short(tok), max_digits))
    v = int(tok)
    if (lo is not None and v < lo) or (hi is not None and v > hi):
        raise Refuse("line %d: %s %d is outside %s..%s" % (no, what, v, lo, hi))
    return v


def improves(value, record, direction):
    return value > record if direction == "above" else value < record


def run(program, check):
    """Entry point of a checker: check(record, lines) returns a dict with at least
    value (exact, int or str), improved (bool) and optionally reason and details."""
    out = {"checker": program, "checker_version": VERSION}
    code = 2
    try:
        if len(sys.argv) != 3:
            raise SystemExit("usage: python3 -I %s.py <record.json> <answer file>" % program)
        with open(sys.argv[1], encoding="utf-8") as f:
            rec = json.load(f)
        if rec.get("program") != program:
            raise SystemExit("record %s is for program %r, not %r" % (sys.argv[1], rec.get("program"), program))
        out["problem"] = rec["id"]
        out["record"] = rec.get("record")
        out["direction"] = rec.get("direction")
        lim = rec["limits"]
        cpu, mem = int(lim["cpu_seconds"]), int(lim["memory_mb"])
        # time: CPU (SIGXCPU at the soft limit, killed at the hard one) and wall clock (SIGALRM); memory: address space
        signal.signal(signal.SIGXCPU, _on_timeout)
        signal.signal(signal.SIGALRM, _on_timeout)
        resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu + 5))
        signal.alarm(2 * cpu + 5)
        # (the hard limits leave room to write the verdict once a soft limit is hit)
        resource.setrlimit(resource.RLIMIT_AS, (mem << 20, (mem + 256) << 20))
        try:
            lines, out["file_sha256"] = read_lines(sys.argv[2], int(lim["max_bytes"]), int(lim.get("max_line", 4096)),
                                                   int(lim.get("max_lines", 200000)))
            res = check(rec, lines)
            signal.alarm(0)
            out["value"] = res["value"]
            out.update(res.get("details", {}))
            if res["improved"]:
                out["verdict"], code = "accepted", 0
                out["reason"] = res.get("reason") or "valid, and better than the record"
            else:
                out["verdict"], code = "refused", 1
                out["reason"] = res.get("reason") or "no improvement: valid, but not better than the record"
        except Refuse as e:
            out["verdict"], code = "refused", 1
            out["reason"] = e.reason
            out.update(e.details)
        except _Timeout:
            out["verdict"], code = "refused", 1
            out["reason"] = "time limit (%d s of CPU, or %d s of wall time) reached" % (cpu, 2 * cpu + 5)
        except MemoryError:
            resource.setrlimit(resource.RLIMIT_AS, ((mem + 256) << 20, (mem + 256) << 20))
            out["verdict"], code = "refused", 1
            out["reason"] = "memory limit (%d MB) reached" % mem
        except RecursionError:
            out["verdict"], code = "refused", 1
            out["reason"] = "structure too deep"
    except SystemExit as e:
        out["verdict"], out["reason"], code = "error", str(e), 2
    except Exception as e:  # our own fault (record or checker), never the contributor's
        out["verdict"], out["reason"], code = "error", "checker error: %s: %s" % (type(e).__name__, e), 2
    signal.alarm(0)
    sys.stdout.write(json.dumps(out, sort_keys=True, ensure_ascii=True) + "\n")
    sys.stdout.flush()
    os._exit(code)

