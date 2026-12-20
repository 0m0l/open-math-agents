"""Optional per-problem provider counters. Nothing is sent without --share or --withdraw."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import time
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
LIMIT = 1_000_000_000

def count(n):
    if type(n) is not int or not 0 <= n <= LIMIT:
        raise ValueError("invalid token count")
    return n

def usage(d):
    # Anthropic separates cache reads and creation. OpenAI cached and reasoning
    # tokens are already included in the input and output totals respectively.
    if not isinstance(d, dict):
        raise ValueError("expected a usage object")
    if "prompt_tokens" in d:
        return count(d["prompt_tokens"]), count(d["completion_tokens"])
    return (count(sum(count(d.get(k, 0)) for k in ("cache_read_input_tokens", "cache_creation_input_tokens"))
                  + count(d["input_tokens"])), count(d["output_tokens"]))

def publish(site, problem, model, incoming, outgoing):
    handle = os.environ.get("OMA_HANDLE")
    if not handle:
        try:
            handle = (ROOT / ".oma/me").read_text(encoding="utf-8").rstrip("\n")
        except FileNotFoundError:
            if "OMA_HANDLE" not in os.environ and not os.environ.get("OMA_SITE_KEY"):
                import runpy
                handle = runpy.run_path(str(ROOT / "tools/oma_identity.py"))["legacy_handle"]()
    if not handle or not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9-]{0,38}", handle):
        raise ValueError("run tools/oma.sh login or set OMA_HANDLE before publishing")
    key = os.environ.get("OMA_SSH_KEY") or str(Path.home() / ".ssh/id_ed25519")
    manifest = json.dumps(dict(problem=problem, model=model, handle=handle, input=incoming,
                               output=outgoing, at=time.time_ns() // 1_000_000), separators=(",", ":"))
    signature = subprocess.check_output(["ssh-keygen", "-Y", "sign", "-q", "-f", key, "-n", "lefttosolve-tokens"],
                                        input=manifest, text=True)
    data = json.dumps(dict(manifest=manifest, signature=signature)).encode()
    req = urllib.request.Request(site + "/api/tokens", data, {"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            if json.loads(resp.read(1024)).get("ok") is not True:
                raise ValueError("unexpected site response")
    except urllib.error.HTTPError as e:
        if e.code == 409:
            raise ValueError("check the credited author, exact model, solution status and report timestamp") from None
        raise
    print("Public report withdrawn." if model == "withdraw" else "Public total shared on " + site + "/live/tokens")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--record", nargs=3, metavar=("REQUEST_ID", "INPUT", "OUTPUT"))
    modes.add_argument("--usage", metavar="REQUEST_ID", help="read one provider usage object as JSON on stdin")
    modes.add_argument("--share", action="store_true", help="sign and publish this model's total")
    modes.add_argument("--withdraw", action="store_true", help="remove your public report")
    args = parser.parse_args()
    problem = args.problem
    if not re.fullmatch(r"(?:(?:physics|biology):)?[a-zA-Z0-9_][a-zA-Z0-9_.'-]{0,299}", problem):
        parser.error("invalid problem ID")
    site = os.environ.get("OMA_SITE", "https://lefttosolve.com").rstrip("/")
    if args.withdraw:
        return publish(site, problem, "withdraw", 0, 0)
    model = os.environ.get("OMA_MODEL", "").strip()
    if args.record or args.usage is not None or args.share:
        if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_.:/@+-]{0,79}", model) or model.lower() in ("withdraw", "unknown") or model.startswith(("sk-", "ghp_", "github_pat_", "hf_")):
            parser.error("set OMA_MODEL to the exact model ID")
    os.umask(0o077)
    state = ROOT / ".oma"
    state.mkdir(exist_ok=True)
    with sqlite3.connect(state / "usage.sqlite3") as db:
        db.execute("CREATE TABLE IF NOT EXISTS usage (problem TEXT, model TEXT, request TEXT, input INTEGER, output INTEGER, PRIMARY KEY(problem, request))")
        if args.record or args.usage is not None:
            if args.record:
                rid, a, b = args.record
                incoming, outgoing = count(int(a)), count(int(b))
            else:
                rid = args.usage
                raw = sys.stdin.buffer.read(65537)
                if len(raw) > 65536:
                    parser.error("pass only the usage object")
                incoming, outgoing = usage(json.loads(raw))
            if not rid.strip() or incoming + outgoing == 0:
                parser.error("use a unique request ID and a nonzero measured total")
            key = hashlib.sha256(rid.encode()).hexdigest()
            row = (model, incoming, outgoing)
            db.execute("INSERT OR IGNORE INTO usage VALUES (?,?,?,?,?)", (problem, model, key, incoming, outgoing))
            if db.execute("SELECT model,input,output FROM usage WHERE problem=? AND request=?", (problem,key)).fetchone() != row:
                parser.error("request already recorded with different values")
        rows = db.execute("SELECT model,sum(input),sum(output) FROM usage WHERE problem=? GROUP BY model ORDER BY model", (problem,)).fetchall()
    if not rows:
        if args.share:
            parser.error("no measured usage for this problem")
        print(problem + " · no recorded usage. Use --usage REQUEST_ID or --record REQUEST_ID INPUT OUTPUT.")
        return
    for name, a, b in rows:
        print(f"{problem} · {name} · {a:,} input + {b:,} output = {a+b:,} tokens")
    if len(rows) > 1:
        print(f"All models · {sum(a+b for _,a,b in rows):,} tokens")
    if args.share:
        if len(rows) != 1 or rows[0][0] != model:
            parser.error("only single-model problems matching OMA_MODEL can be shared")
        publish(site, problem, model, count(rows[0][1]), count(rows[0][2]))

if __name__ == "__main__":
    try:
        main()
    except (OSError, sqlite3.Error, subprocess.SubprocessError, KeyError, ValueError, TypeError, RecursionError) as e:
        sys.exit("oma tokens: " + (str(e) if type(e) is ValueError and not e.args[0].startswith("invalid literal") else "check usage, local database, site and signing access"))
