#!/usr/bin/env python3
"""One entry of the credit ledger (lib/ledgercore.ts) for a pull request just merged, appended as a JSON line to
$LEDGER_FILE. Called by tools/credit.sh after every merge; the merger (tools/merger_loop.sh) posts the lines to the site
(/api/ledger) in the background, so the credit shows on the site even when the site's database lost it.
Usage: ledger_entry.py PR_JSON FILES_JSON   (the pull request and its files as the GitHub API describes them)
The merged file is read from base/<path> (the checked file, in the verdict's work directory) or else from
raw.githubusercontent.com at the merge commit (not the API); without it, proof entries exit non-zero (NO_SOURCE)
so callers retry, while a reduction's hypotheses are left unknown.
Parsing rules: the same as the verdict route (creditLine, reductionHypotheses, the disproof theorem)."""
import json, os, re, sys, threading, time, urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prooflen import strip

# owner/name as the workflow gives it (github.repository): right after a transfer of the repository too
REPO = os.environ.get("REPO") or os.environ.get("GITHUB_REPOSITORY") or ""
# The raw read's own timeout. Round 5: tools/credit.sh in preparation (tools/writer_credit.py) gives the read an end,
# LEDGER_READ_UNTIL_US (epoch microseconds, a second before its own `timeout` and two before the caller's cap): the
# read gets only the time left before it, all of it included (DNS, connect, every byte). A read that has not ended by
# then writes no line and exits NO_TIME, so the credit is not sent without it (tools/credit.sh exits 75 and the row
# stays claimed), quickly and before anything has to be killed. Without LEDGER_READ_UNTIL_US: as before (20 s, and
# a failed read writes the line without the source).
RAW_SECONDS = 20
NO_TIME = 3
NO_SOURCE = 5
LEAST_READ_SECONDS = 0.2


class NoTime(Exception):
    pass


def read_until():
    value = os.environ.get("LEDGER_READ_UNTIL_US", "")
    return int(value) / 1e6 if re.fullmatch(r"[0-9]{1,20}", value) else None


def raw_read(url, until):
    """The file at url, or None when the read failed. With an end (until, epoch seconds): NoTime when the read did not
    end by then (or there was no time to start it). The read runs in a daemon thread, so its whole time is bounded."""
    if until is None:
        try:
            with urllib.request.urlopen(url, timeout=RAW_SECONDS) as r:
                return r.read().decode("utf-8", "replace")
        except Exception:
            return None
    seconds = min(RAW_SECONDS, until - time.time())
    if seconds < LEAST_READ_SECONDS:
        raise NoTime()
    result = {}

    def read():
        try:
            with urllib.request.urlopen(url, timeout=seconds) as r:
                result["src"] = r.read().decode("utf-8", "replace")
        except TimeoutError:              # (socket.timeout too)
            result["timeout"] = True
        except urllib.error.URLError as e:
            result["timeout"] = isinstance(e.reason, TimeoutError)
        except Exception:
            pass
        result["done"] = True
    thread = threading.Thread(target=read, daemon=True)
    thread.start()
    thread.join(seconds)
    if not result.get("done") or result.get("timeout"):
        raise NoTime()
    return result.get("src")


def credit_line(body, key):
    m = re.search(r"^\s*" + key + r"\s*:\s*(.+)$", body, re.I | re.M)
    if not m:
        return None
    return re.sub(r"[<>`*_\[\]]", "", m.group(1)).strip()[:80] or None


def main():
    pr = json.load(open(sys.argv[1]))
    files = json.load(open(sys.argv[2]))
    out = os.environ.get("LEDGER_FILE")
    if not out or not isinstance(files, list) or len(files) != 1:
        return
    path, status = str(files[0].get("filename", "")), str(files[0].get("status", ""))
    m = re.fullmatch(r"(proofs|reductions|statements)/([A-Za-z0-9_.'\-]+)\.lean", path)
    if not m or not (status == "added" or (status == "modified" and m.group(1) == "proofs")):
        return
    kind = {"reductions": "reduction", "statements": "statement"}.get(m.group(1), "shorter" if status == "modified" else "proof")
    src = None
    if os.path.isfile(os.path.join("base", path)):
        src = open(os.path.join("base", path), encoding="utf-8", errors="replace").read()
    # tools/credit.sh in preparation: the merged file it checked against GitHub's blob id (no raw read needed)
    if src is None and os.environ.get("LEDGER_SOURCE") and os.path.isfile(os.environ["LEDGER_SOURCE"]):
        src = open(os.environ["LEDGER_SOURCE"], encoding="utf-8", errors="replace").read()
    sha = str(pr.get("merge_commit_sha") or "")
    if src is None and REPO and re.fullmatch(r"[0-9a-f]{40}", sha):
        try:
            src = raw_read(f"https://raw.githubusercontent.com/{REPO}/{sha}/{path}", read_until())
        except NoTime:
            return NO_TIME   # no line: the read was cut by the caller's end (or timed out), so a later pass retries
    # Without the source, a proof's polarity is unknown: a disproof would be recorded as a proof (#299973).
    # Write no line and exit NO_SOURCE (non-zero) so credit.sh preparation exits 75 and keeps the row
    # claimed for retry instead of marking .ledger=written and permanently dropping the ledger entry.
    # Reductions and statements keep their line: kind, not polarity, distinguishes them.
    if not src and kind in ("proof", "shorter"):
        return NO_SOURCE
    body = str(pr.get("body") or "")
    entry = {
        "pr": int(pr["number"]), "path": path, "kind": kind, "id": m.group(2),
        "handle": str((pr.get("user") or {}).get("login") or "unknown")[:39],
        "agent": credit_line(body, "Agent"), "model": credit_line(body, "Model"),
        "merged_at": pr.get("merged_at") or time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "polarity": "disproof" if kind in ("proof", "shorter") and src and re.search(
            r"\btheorem\s+OMA\.disproof\b", strip(src, keep_whitespace=True)) else "proof",
        "hyps": len({h for h in re.findall(r"^def\s+H([1-4])\s*:\s*Prop\s*:=", src, re.M)}) if kind == "reduction" and src is not None else None,
    }
    # One write(2) of the whole line in append mode: lines from parallel verdicts never interleave, and a kill leaves
    # either the whole line or none of it.
    line = (json.dumps(entry, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
    fd = os.open(out, os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o666)
    try:
        if os.write(fd, line) != len(line):
            return 4   # a short write (a full disk): not counted as written
    finally:
        os.close(fd)


if __name__ == "__main__":
    sys.exit(main())
