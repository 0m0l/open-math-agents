"""Opt-in verdict batch transport. JSONL input: {id, item}; output: {id, status, body, state}.

Only a valid indexed item answer can acknowledge credit. Transport/envelope errors,
missing indexes and malformed answers remain owed. No third-party dependencies.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import time

FINAL = frozenset(("unknown_problem", "unknown_step", "unknown_target", "bad_reduction",
                   "too_many_reductions", "not_a_single_new_file", "not_a_proof", "hyps_out_of_range", "bad_request"))
# Keep lib/creditbatch.ts MAX_CREDIT_BATCH_ITEMS in sync (subrequest budget in CHANGES.md).
MAX_ITEMS = 30


def state(status, body):
    if 200 <= status < 300 and body.get("ok") is True:
        return "ok"
    if status < 500 and status not in (401, 403, 408, 429) and body.get("error") in FINAL:
        return "refused"
    return "owed"


def token():
    existing = os.environ.get("CREDIT_BATCH_OIDC") or os.environ.get("SITE_OIDC")
    if existing:
        return existing
    url = os.environ.get("ACTIONS_ID_TOKEN_REQUEST_URL")
    if not url:
        return ""
    seconds = seconds_left(30)   # (r10: within the caller's deadline too)
    result = subprocess.run(["curl", "-fsS", "-m", str(seconds), "-H",
                             "Authorization: bearer " + os.environ.get("ACTIONS_ID_TOKEN_REQUEST_TOKEN", ""),
                             url + "&audience=lefttosolve.com"], capture_output=True, check=True, timeout=seconds + 5)
    return json.loads(result.stdout).get("value", "")


# The caller's deadline (time.monotonic()), when it has one (tools/writer_credit.py, whose callers kill it at 130 s):
# no HTTP call starts unless it can finish by then, and each call's own timeout is cut to it. None: no deadline.
DEADLINE = None
# The longest a single call takes (post_single: curl -m 15, killed at 20 s), and the least a chunk call is given.
SINGLE_SECONDS = 20
BATCH_MIN_SECONDS = 10


def seconds_left(default):
    """default, cut to the time left before DEADLINE (never below 1 s)."""
    if DEADLINE is None:
        return default
    return max(1, min(default, int(DEADLINE - time.monotonic())))


def late(needed):
    """True when a call that may take `needed` seconds would not end before DEADLINE."""
    return DEADLINE is not None and time.monotonic() + needed > DEADLINE


def post(items):
    # A new token for every HTTP chunk; a long drain must not reuse an expired Actions token.
    payload = json.dumps({"oidc": token(), "items": items}).encode()
    site = os.environ.get("OMA_SITE", "https://lefttosolve.com").rstrip("/")
    seconds = seconds_left(15 if len(items) == 1 else min(420, 60 + len(items)))
    # Keep HTTP error bodies: batch_disabled is the only envelope authorizing a single-call fallback.
    result = subprocess.run(["curl", "-sS", "-m", str(seconds), "-X", "POST", site + "/api/verdict/batch",
                             "-H", "Content-Type: application/json", "--data-binary", "@-",
                             "--write-out", "\n%{http_code}"],
                            input=payload, capture_output=True, check=True, timeout=seconds + 5)
    raw, status = result.stdout.rsplit(b"\n", 1)
    response = json.loads(raw)
    if int(status) != 200 and not (int(status) == 503 and response.get("error") == "batch_disabled"
                                  and "results" not in response):
        raise ValueError("unconfirmed batch HTTP response")
    return response


def post_single(item):
    payload = json.dumps({**item, "oidc": token()}).encode()
    site = os.environ.get("OMA_SITE", "https://lefttosolve.com").rstrip("/")
    seconds = seconds_left(15)
    result = subprocess.run(["curl", "-sS", "-m", str(seconds), "-X", "POST", site + "/api/verdict",
                             "-H", "Content-Type: application/json", "--data-binary", "@-",
                             "--write-out", "\n%{http_code}"], input=payload, capture_output=True,
                            check=True, timeout=seconds + 5)
    body, status = result.stdout.rsplit(b"\n", 1)
    return int(status), json.loads(body)


def answer(entry, status, body, disabled, single=False):
    # The opt-in fallback may send a child before its parent is registered.
    # Keep missing dependencies owed without changing the ordinary single path.
    result_state = ("owed" if disabled and body.get("error") in ("unknown_step", "unknown_target")
                    else state(status, body))
    result = {"id": entry["id"], "status": status, "body": body, "state": result_state}
    if single:
        result["single"] = True  # sent alone: the caller may settle it now, before the rest of its chunk
    return result


UNCONFIRMED = (503, {"error": "batch_unconfirmed"})
UNSENT = (503, {"error": "batch_unsent"})  # not sent: DEADLINE left no time for it


def iter_submit(entries, send=post, single=post_single, memo=None):
    """Yield per-item answers while retaining the server switch for this run (memo: {"disabled": bool}, kept across
    calls when the caller passes the same dict). With the server's switch off (batch_disabled), each item is sent alone
    and its answer is yielded as soon as it comes, so the caller can settle it at once. Nothing starts past DEADLINE:
    an item it leaves unsent is yielded owed (batch_unsent)."""
    memo = {} if memo is None else memo
    for start in range(0, len(entries), MAX_ITEMS):
        chunk = entries[start:start + MAX_ITEMS]
        if not memo.get("disabled"):
            if late(BATCH_MIN_SECONDS):
                for entry in chunk:
                    yield answer(entry, *UNSENT, False)
                continue
            indexed = {}
            try:
                response = send([{k: v for k, v in entry["item"].items() if k != "oidc"} for entry in chunk])
                if response.get("error") == "batch_disabled" and "results" not in response:
                    memo["disabled"] = True
                else:
                    rows = response.get("results")
                    if not isinstance(rows, list):
                        raise ValueError("missing results")
                    memo["disabled"] = False  # (round 3) the server answered a batch call: its switch is on
                    seen = set()
                    for row in rows:
                        if not isinstance(row, dict):
                            raise ValueError("invalid result")
                        index = row.get("index")
                        if type(index) is not int or not 0 <= index < len(chunk) or index in seen:
                            raise ValueError("invalid or duplicate index")
                        seen.add(index)
                        status, body = row.get("status"), row.get("body")
                        if type(status) is not int or not 200 <= status <= 599 or not isinstance(body, dict):
                            continue
                        indexed[index] = (status, body)
            except (OSError, ValueError, TypeError, AttributeError, subprocess.SubprocessError):
                indexed = {}
            if not memo.get("disabled"):
                for index, entry in enumerate(chunk):
                    yield answer(entry, *indexed.get(index, UNCONFIRMED), False)
                continue
        for entry in chunk:
            if late(SINGLE_SECONDS):
                yield answer(entry, *UNSENT, True)
                continue
            status, body = UNCONFIRMED
            try:
                got_status, got_body = single(entry["item"])
                if type(got_status) is int and 200 <= got_status <= 599 and isinstance(got_body, dict):
                    status, body = got_status, got_body
            except (OSError, ValueError, TypeError, AttributeError, subprocess.SubprocessError):
                pass  # An unacknowledged single remains owed too.
            yield answer(entry, status, body, True, single=True)


def submit(entries, send=post, single=post_single):
    return list(iter_submit(entries, send, single))


def deadline_from_env():
    """r10 (Codex/Neon 4): the caller's CREDIT_DEADLINE (epoch seconds: tools/credit_retries.py child_run, the sweep's
    children, tools/writer_credit.py) as DEADLINE, so that no call starts that could not end by it. Unset or malformed:
    no deadline, as before."""
    value = os.environ.get("CREDIT_DEADLINE", "")
    if value.isdigit() and len(value) <= 12:
        return time.monotonic() + (int(value) - time.time())
    return None


def main():
    global DEADLINE
    if os.environ.get("OMA_CREDIT_BATCH") != "1":
        raise SystemExit("batch credit requires OMA_CREDIT_BATCH=1")
    if DEADLINE is not None:
        return run_main()
    DEADLINE = deadline_from_env()
    try:
        return run_main()
    finally:
        DEADLINE = None   # (an in-process caller, a test, keeps its own)


def run_main():
    mode = sys.argv[1]
    if mode == "single":
        answers = submit([{"id": "0", "item": json.loads(Path(sys.argv[2]).read_text())}])
        print(json.dumps(answers[0]["body"], separators=(",", ":")))
        return int(answers[0]["state"] == "owed")
    if mode != "send":
        raise SystemExit("expected send INPUT.jsonl OUTPUT.jsonl or single PAYLOAD.json")
    entries = [json.loads(line) for line in Path(sys.argv[2]).read_text().splitlines() if line.strip()]
    # Flush each confirmed chunk to disk. An interrupted later chunk cannot erase earlier answers.
    with Path(sys.argv[3]).open("w") as output:
        for result in iter_submit(entries):
            print(json.dumps(result, separators=(",", ":")), file=output, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
