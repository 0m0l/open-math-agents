#!/usr/bin/env python3
"""Live shadow of the leanfast checking server against the official verdicts (.github/workflows/leanfast-shadow-live.yml).

The one-shot shadow on the leanfast-client branch (tests/leanfast_shadow.py) compared a fixed sample once. This one runs
on a schedule and follows live traffic: each run sends leanfast every .lean file under proofs/, statements/ and
reductions/ added or changed on main since the previous run (all officially accepted: they are on main), checked at
the current main head with their real repo paths, and adds the comparison to the leanfast-results branch (live/). It
touches no lane, runs no file and never changes a verdict: files are only sent to leanfast as data and its answers
recorded. Only public files are used (nothing from a site claim before it lands).

These files are on main, so the server's own on-main rule (shortest proof / already on main) would refuse every one of
them: the run signs with a SHADOW key (LEANFAST_KEY_ID = the gateway's shadow key, e.g. lts-shadow-1) and asks
"skip_checks": ["shortest"]; lint, compile, guard and axioms run as usual. Only answers marked parity "shadow" are
counted; any other answer, or a refusal of skip_checks, stops the run with an error and keeps the files.

The figure that matters for a fast-reject pre-pass is a FALSE REJECT: a file on main that leanfast rejects. Each one is
printed as a workflow warning and kept in live/summary.json. (Officially rejected files are not followed here: the only
trustworthy per-file source for them is the merger's own record, not pull request comments anyone can write. The
one-shot shadow still samples them on demand.)

Polite to the server (it is FIFO and shared with real site jobs):
  - before EVERY submit GET /v1/capacity; anything queued (queued_all > 0) or no room -> stop sending for this run;
  - a 429 on submit -> stop sending for this run;
  - batches of at most BATCH (50) files and at most the server's free room, one at a time, tagged client_batch_id
    "shadow-<run>-<attempt>-<k>"; a submit whose answer was lost (transport error, 5xx) is sent again with the same
    tag, which the server answers with the same batch;
  - each batch carries an `order` key far behind real traffic, so a queued real job always runs first;
  - lease_s: if this run dies, the server cancels its queued shadow jobs by itself;
  - jobs still unanswered when the run's wait budget (WAIT_S) ends are cancelled and go back to the backlog.
Nothing is lost silently: files not sent (server busy, 429, read failures, over MAX_FILES, cancelled jobs) stay in the
backlog in live/state.json and go first next run; an item that fails ATTEMPTS_MAX times, a file the server cannot take
(path or size outside its limits, a 400/422 for that file alone: a refused batch is halved until the file is found; a
413 for one file is tried again next run; other 4xx stop the run and keep the files) and
backlog overflow are recorded under "skipped" in live/summary.json. A cursor that cannot be joined to main is an
annotation and recorded under "cursor_resets".
The run never walks main's history (deepening this repository takes minutes per step): it diffs two snapshots, the
cursor commit and the head, each fetched alone (treeless, depth 1).

Env: LEANFAST_URL / LEANFAST_KEY_ID / LEANFAST_SECRET (as tools/leanfast.py), MAIN_URL (git URL of the repository; main's head is
fetched into MAIN_DIR without history; unset: MAIN_DIR is used as it is), STATE_DIR (holds live/ of leanfast-results; empty on the
very first run), OUT_DIR (where the new live/ files are written), RUN_ID, RUN_ATTEMPT, and optional MAX_FILES (200),
BATCH (50), WAIT_S (2400: no submit or wait after it), RUN_BUDGET_S (3000: every git command, the wait and the
cancels end within it, well under the job's timeout), START_AT (a commit to start from: used
only on the first run or when a force push took the cursor away; default main's head, nothing sent). Progress lines go to stderr as they happen (the step log).
Writes OUT_DIR/live/state.json, summary.json and rows-<UTC day>.jsonl (only this run's rows); a Markdown digest on stdout.
Never stores file contents (only path, sha256, verdicts, reasons and a log tail for disagreements); never prints the key.
"""
import hashlib, importlib.util, json, os, pathlib, re, secrets, signal, subprocess, sys, time, urllib.error, urllib.parse, urllib.request

root = pathlib.Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("leanfast", root / "tools/leanfast.py")
lf = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(lf)

DIRS = ("proofs/", "statements/", "reductions/")
ORDER_BEHIND = 10 ** 12          # order keys are arrival ms * 1000: this is ~11.6 days behind any real job
LEASE_S = 600
BACKLOG_MAX = 5000
ATTEMPTS_MAX = 5
MAX_FILE_BYTES = 2 << 20         # the gateway's per-file limit
BATCH_BYTES = 8 << 20            # source bytes per batch: encoding one request stays well under a second
KEEP_LIST = 200


class Retry(Exception):
    """A failure worth trying again next run."""


def env_int(k, d, lo=None):
    try:
        v = int(os.environ.get(k, "") or d)
    except ValueError:
        v = d
    return max(lo, v) if lo is not None else v


def iso(t: float) -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))


# ---------------------------------------------------------------- pure helpers (tested in tests/test_leanfast_shadow_live.py)

def is_candidate(path: str) -> bool:
    return path.endswith(".lean") and path.startswith(DIRS) and ".." not in path.split("/")


def gateway_path_ok(p: str) -> bool:
    """The gateway's valid_path: a file name, optionally under one directory of [A-Za-z0-9_-]."""
    name = p.rsplit("/", 1)[-1]
    d = p.split("/", 1)[0] if "/" in p else None
    dir_ok = d is None or (d != "" and all(c.isascii() and (c.isalnum() or c in "_-") for c in d))
    return dir_ok and p.count("/") <= 1 and name.endswith(".lean") and len(name) > 5 \
        and all(c.isascii() and (c.isalnum() or c in "_.'-") for c in name)


def merge_backlog(backlog: list, new: list, limit: int = BACKLOG_MAX):
    """Backlog first (oldest first), then new items; one entry per key (the newer entry wins, keeping the older place
    and attempt count); returns (items, dropped items)."""
    pos, out = {}, []
    for it in backlog + new:
        k = it["key"]
        if k in pos:
            old = out[pos[k]]
            out[pos[k]] = {**it, "attempts": old.get("attempts", 0)}
            continue
        pos[k] = len(out)
        out.append(it)
    cut = max(0, len(out) - limit)
    return out[cut:], out[:cut]


def classify(official: str, verdict) -> str:
    v = verdict if verdict in ("accepted", "rejected") else "fault"
    return f"{official}->{v}"


def add_summary(summary: dict, rows: list, skipped: list, run: dict, reset: dict | None = None) -> dict:
    s = {"matrix": dict(summary.get("matrix") or {}), "false_rejects": list(summary.get("false_rejects") or []),
         "skipped": list(summary.get("skipped") or []), "skipped_total": int(summary.get("skipped_total") or 0),
         "cursor_resets": list(summary.get("cursor_resets") or []),
         "runs": list(summary.get("runs") or []), "since": summary.get("since") or run.get("when")}
    for r in rows:
        k = classify(r["official"], r["leanfast"])
        s["matrix"][k] = s["matrix"].get(k, 0) + 1
        if k == "accepted->rejected":
            s["false_rejects"].append({k2: r.get(k2) for k2 in ("when", "path", "sha256", "oma_commit", "reason", "log")})
    s["false_rejects"] = s["false_rejects"][-KEEP_LIST:]
    s["skipped_total"] += len(skipped)
    s["skipped"] = (s["skipped"] + skipped)[-KEEP_LIST:]
    if reset:
        s["cursor_resets"] = (s["cursor_resets"] + [reset])[-KEEP_LIST:]
    s["runs"] = (s["runs"] + [run])[-KEEP_LIST:]
    acc = sum(v for k, v in s["matrix"].items() if k.startswith("accepted->"))
    s["false_reject_rate"] = round(s["matrix"].get("accepted->rejected", 0) / acc, 5) if acc else None
    return s


def not_shadow(result: dict) -> bool:
    """A verdict the shadow must not count: accepted/rejected without parity "shadow" (the on-main check was not
    skipped). Faults without it (the gateway's own timeouts, crashes) are retried, not fatal."""
    return result.get("verdict") in ("accepted", "rejected") and result.get("parity") != "shadow"


def cancelled(result: dict) -> bool:
    """A job the server cancelled (lease expired, DELETE): no verdict, to be sent again, not counted."""
    return result.get("state") == "cancelled" or (not result.get("verdict") and result.get("reason") == "cancelled")


# ---------------------------------------------------------------- git

GIT_TIMEOUT = 300                # any one git command; also clipped to what is left of the run's budget
STOP_S = 10                      # what stopping a git command can take (TERM, KILL, reap): kept out of its allowance
RUN_END = [float("inf")]         # nothing (git, HTTP, sleeps) runs past this (set in main from RUN_BUDGET_S)
WAIT_END = [float("inf")]        # no submit, capacity check or wait past this (WAIT_S)
SHA = re.compile(r"[0-9a-f]{40}")
GIT_CFG = ("-c", "gc.auto=0", "-c", "maintenance.auto=false")   # no background gc/maintenance child holding pipes
MISSING = ("not our ref", "unadvertised object", "no such remote ref", "couldn't find remote ref")


def flat(x, n: int = 300) -> str:
    """Server- or file-derived text for one log line: no line breaks, no '::' (workflow command markers)."""
    return re.sub(r":(?=:)", ": ", re.sub(r"[\r\n\x00-\x08\x0b-\x1f]+", " ", str(x)))[:n]


def esc(x) -> str:
    """The message of a ::warning:: / ::error:: workflow command."""
    return str(x).replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def md(x) -> str:
    """Server text in the Markdown step summary: flattened, Markdown/HTML characters escaped."""
    return re.sub(r"([\\`*_\[\]<>|#!~&])", r"\\\1", flat(x))


def log(msg: str):
    """Progress on stderr, at once (the step log shows where a run spends its time)."""
    print(f"[{time.strftime('%H:%M:%SZ', time.gmtime())}] {flat(msg, 500)}", file=sys.stderr, flush=True)


def left() -> float:
    return RUN_END[0] - time.time()


def nap(s: float):
    """Sleep, but never past the run's end."""
    time.sleep(max(0.0, min(s, left())))


def _stop(p: subprocess.Popen):
    """End a git process group: TERM (git removes its lock files), then KILL; drain the pipes without hanging."""
    for sig, wait in ((signal.SIGTERM, 2), (signal.SIGKILL, 5)):
        if p.returncode is not None:  # reaped already: its group id may belong to someone else now
            return
        try:
            os.killpg(p.pid, sig)
        except (ProcessLookupError, PermissionError):
            pass
        try:
            p.communicate(timeout=wait); return
        except subprocess.TimeoutExpired:
            continue
    for f in (p.stdout, p.stderr):  # a detached grandchild still holds a pipe: stop reading it
        try:
            f.close()
        except Exception:  # noqa: BLE001
            pass
    try:
        p.wait(timeout=2)  # reap git itself (KILLed above)
    except subprocess.TimeoutExpired:
        pass


def git_run(*a, lazy=True, cap=GIT_TIMEOUT) -> subprocess.CompletedProcess:
    """git in MAIN_DIR with a timeout (cap, and never past the run's end). On timeout, or any interruption, the whole
    process group is stopped (a lazy fetch's git-remote-https would otherwise keep the pipes open), and
    subprocess.TimeoutExpired (or the interruption) is raised."""
    t = min(cap, left() - STOP_S)
    if t <= 0:
        raise subprocess.TimeoutExpired(["git", *a], 0)
    env = {**os.environ, "GIT_TERMINAL_PROMPT": "0", "GIT_LITERAL_PATHSPECS": "1"}
    if not lazy:
        env["GIT_NO_LAZY_FETCH"] = "1"  # a presence check must not fetch
    p = subprocess.Popen(["git", *GIT_CFG, "-C", os.environ["MAIN_DIR"], *a], stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, env=env, start_new_session=True)
    try:
        out, err = p.communicate(timeout=t)
    except BaseException:
        _stop(p)
        raise
    return subprocess.CompletedProcess(p.args, p.returncode, out, err)


def git(*a) -> str:
    r = git_run(*a)
    if r.returncode != 0:
        raise SystemExit(f"git {a[0]} failed: {flat(r.stderr.decode('utf-8', 'replace')[-300:])}")
    return r.stdout.decode("utf-8")


def git_ok(*a, lazy=True, cap=GIT_TIMEOUT) -> bool:
    return git_run(*a, lazy=lazy, cap=cap).returncode == 0


def _unlock():
    """A killed fetch may leave lock files behind: clear them before trying again (only this run uses MAIN_DIR)."""
    for f in ("shallow.lock", "index.lock", "FETCH_HEAD.lock"):
        try:
            (pathlib.Path(os.environ["MAIN_DIR"]) / ".git" / f).unlink()
        except (FileNotFoundError, OSError):
            pass


def fetch(*what, cap=120) -> str:
    """Fetch commits alone (treeless, depth 1). Returns 'ok', 'missing' (the server says it has no such commit: gone
    after a force push) or 'failed' (anything else: timeout, network, server error)."""
    try:
        r = git_run("fetch", "-q", "--depth=1", "--filter=tree:0", "--no-tags", "origin", *what, cap=cap)
    except subprocess.TimeoutExpired:
        _unlock(); return "failed"
    if r.returncode == 0:
        return "ok"
    err = r.stderr.decode("utf-8", "replace").lower()
    _unlock()
    return "missing" if any(m in err for m in MISSING) else "failed"


def fetch_main() -> str:
    """main's head commit, without history: a treeless depth-1 fetch (trees and blobs come lazily, only those read).
    Deepening this repository's history takes minutes per step, so the run never walks history: it diffs two
    snapshots (the cursor commit and the head). Without MAIN_URL, MAIN_DIR is used as it is (tests)."""
    if not os.environ.get("MAIN_URL"):
        return git("rev-parse", "HEAD").strip()
    d = os.environ["MAIN_DIR"]
    subprocess.run(["git", "init", "-q", d], check=True, timeout=60, capture_output=True)
    for k, v in (("remote.origin.url", os.environ["MAIN_URL"]), ("remote.origin.promisor", "true"),
                 ("remote.origin.partialclonefilter", "tree:0"), ("gc.auto", "0"), ("maintenance.auto", "false")):
        git("config", k, v)
    for i in range(3):
        if fetch("HEAD", cap=180) == "ok":
            return git("rev-parse", "FETCH_HEAD").strip()
        log(f"fetching main failed (try {i + 1})")
        if i < 2:
            nap(10 * (i + 1))
    raise SystemExit("fetching main failed 3 times: nothing published, the next run tries again")


def have_commit(c) -> bool:
    return isinstance(c, str) and bool(SHA.fullmatch(c)) and git_ok("cat-file", "-e", f"{c}^{{commit}}", lazy=False)


def get_commit(c) -> str:
    """'ok' when commit `c` is here (fetched alone if needed), 'missing' when the server says it has none,
    'failed' when that cannot be told now. Not a full sha: 'missing'."""
    if not (isinstance(c, str) and SHA.fullmatch(c)):
        return "missing"
    if have_commit(c):
        return "ok"
    if not os.environ.get("MAIN_URL"):
        return "missing"
    for i in range(2):
        how = fetch(c)
        if how == "ok":
            return "ok" if have_commit(c) else "missing"  # fetched, but not a commit
        if how == "missing":
            return "missing"
        if i == 0:
            nap(10)
    return "failed"


def find_base(state: dict, head: str, notes: list):
    """The snapshot to diff from; returns (base, reset record or None). The cursor is the main head of the last run
    that published; files are new when they differ between that snapshot and the head (a diff of two trees, not of
    history). A cursor that cannot be fetched NOW (network, timeout) stops the run: nothing published, the cursor
    stays. A cursor the server no longer has (gone after a force push): the run resumes only from START_AT (a
    dispatch by hand, recorded under cursor_resets); without it the run stops with nothing published and an error
    saying so. It never guesses a place to resume (the head, or a commit picked by date, can skip landed files).
    First run: START_AT (a full sha) if given, else main's head (nothing sent)."""
    cur = state.get("cursor")
    if cur:
        how = get_commit(cur)
        if how == "ok":
            return cur, None
        if how == "failed":
            raise SystemExit(f"cannot fetch the cursor {flat(cur, 40)!r} now: nothing published, the next run tries again")
        gone = f"cursor {flat(cur, 40)!r} is not on the server any more (force push?)"
        start = os.environ.get("START_AT", "").strip()
        if start:
            how = get_commit(start)
            if how != "ok":
                raise SystemExit(f"{gone}; START_AT {flat(start, 60)!r} cannot be used ({how}): nothing published")
            base, why = start, f"START_AT {start[:12]}"
        else:
            msg = (f"{gone}: nothing published; run the workflow by hand with start_at = the last main commit you know "
                   f"was covered (from before the force push)")
            print(f"::error title=leanfast shadow::{esc(msg)}", file=sys.stderr, flush=True)
            raise SystemExit(msg)
        msg = f"{gone}: resuming from {why}"
        print(f"::error title=leanfast shadow::{esc(msg)}", file=sys.stderr, flush=True); notes.append(msg)
        return base, {"when": iso(time.time()), "cursor": cur, "base": base, "why": msg}
    start = os.environ.get("START_AT", "").strip()
    if start:
        if get_commit(start) != "ok":
            raise SystemExit(f"START_AT {flat(start, 60)!r} is not a main commit that can be fetched (a full 40-hex sha)")
        notes.append(f"no cursor yet: starting at START_AT {start[:12]}")
        return start, None
    notes.append(f"no cursor yet: following main from {head[:12]} (nothing sent this run)")
    return head, None


def positives(state: dict, head: str, notes: list):
    """Files added or changed on main since the cursor; returns (items, new cursor, reset record or None, bad names)."""
    base, reset = find_base(state, head, notes)
    out = b""
    if base != head:
        try:
            r = git_run("diff", "-z", "--name-only", "--no-renames", "--diff-filter=AMT", base, head, "--", *DIRS)
        except subprocess.TimeoutExpired:
            raise SystemExit("git diff timed out: nothing published, the next run tries again") from None
        if r.returncode != 0:
            raise SystemExit(f"git diff failed: {flat(r.stderr.decode('utf-8', 'replace')[-300:])}")
        out = r.stdout
    items, bad = [], []
    for raw in out.split(b"\0"):
        if not raw:
            continue
        try:
            p = raw.decode("utf-8")
        except UnicodeDecodeError:
            if raw.endswith(b".lean"):
                bad.append(raw.decode("utf-8", errors="backslashreplace"))
            continue
        if is_candidate(p):
            items.append({"key": "pos:" + p, "kind": "pos", "path": p})
    return items, head, reset, bad


FILE_MODES = ("100644", "100755")  # regular files; a symlink (120000) would send its target path as Lean source


def tree_entries(head: str, paths: list, cap=120) -> dict:
    """{path: (mode, oid)} at head for the given paths (exact names; only blobs). Raises Retry when the tree cannot
    be read."""
    try:
        r = git_run("ls-tree", "-z", head, "--", *paths, cap=cap)
    except subprocess.TimeoutExpired:
        raise Retry("tree read timed out") from None
    if r.returncode != 0:
        raise Retry("tree read failed")
    got = {}
    for e in r.stdout.split(b"\0"):
        meta, sep, name = e.partition(b"\t")
        f = meta.split()
        if sep and len(f) == 3 and f[1] == b"blob":
            got[name.decode("utf-8", "surrogateescape")] = (f[0].decode(), f[2].decode())
    return got


def prefetch(paths: list, head: str, until: float = float("inf")):
    """Best effort: fetch the blobs of a chunk in one request (one lazy fetch per file is ~1 s each). Never past `until`."""
    room = lambda: until - STOP_S - time.time()  # noqa: E731
    if not os.environ.get("MAIN_URL") or not paths or room() < 2:
        return
    try:
        oids = [o for m, o in tree_entries(head, paths, cap=min(60, room())).values()
                if m in FILE_MODES and SHA.fullmatch(o)]
        if oids and room() >= 2:
            r = git_run("-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q", "--no-tags", "--no-write-fetch-head",
                        "--recurse-submodules=no", "--filter=blob:none", "origin", *oids, cap=min(180, room()))
            if r.returncode != 0:
                _unlock(); log(f"prefetch failed (files are read one by one): {r.stderr.decode('utf-8', 'replace')[-200:]!r}")
    except (Retry, subprocess.TimeoutExpired) as e:
        _unlock(); log(f"prefetch: {e or type(e).__name__} (files are read one by one)")


class OutOfTime(Exception):
    """The deadline came before the read could be done (not the file's fault)."""


def content_of(item: dict, head: str, until: float = float("inf")) -> str | None:
    """The file's text at head; None when it is not a regular file on main any more. Raises Retry when it cannot be
    read now, OutOfTime when `until` comes first (each git command gets only the time left)."""
    def cap():
        t = min(120, until - STOP_S - time.time())
        if t < 1:
            raise OutOfTime()
        return t
    try:
        ent = tree_entries(head, [item["path"]], cap=cap()).get(item["path"])
    except Retry:
        if until - STOP_S - time.time() < 1:
            raise OutOfTime() from None
        raise
    if ent is None or ent[0] not in FILE_MODES:
        return None  # deleted or renamed on main since it landed (or a symlink, a submodule, a directory)
    try:
        r = git_run("cat-file", "blob", ent[1], cap=cap())
    except subprocess.TimeoutExpired:
        if until - STOP_S - time.time() < 1:
            raise OutOfTime() from None
        raise Retry("git read timed out") from None
    if r.returncode != 0:  # the blob is fetched here when the prefetch missed it: a network failure
        raise Retry("blob fetch failed")
    return r.stdout.decode("utf-8", errors="replace")


# ---------------------------------------------------------------- server

def load(path, default):
    try:
        return json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    except FileNotFoundError:
        return default


def nonce() -> str:
    return secrets.token_hex(6)  # a signature is good once: two identical GETs in the same second would be refused


FATAL: list = []  # protocol failures (not a shadow key, non-shadow answers): published, then the workflow fails


def req(method: str, path: str, body=None, timeout: float = 30, until: float = float("inf")):
    """A signed request to the server (tools/leanfast.py's request), within `timeout` seconds of wall clock and never
    past `until` or the run's end. It runs in a child process that is killed at the limit: the request really stops,
    and one not sent yet is never sent late. Returns the JSON answer; raises urllib.error.HTTPError (with .detail,
    the first 2000 bytes of its body) for a status >= 400, TimeoutError at the limit, OSError for a transport
    failure."""
    t = min(timeout, left(), until - time.time()) - 1  # 1 s kept for killing and reaping the child
    if t < 1:
        raise TimeoutError("run budget spent")
    spec = json.dumps({"method": method, "path": path, "body": body, "timeout": t}).encode()
    wait = min(t, until - time.time() - 1, left() - 1)  # what is left after building it (BATCH_BYTES keeps that short)
    if wait < 0.5:
        raise TimeoutError("no time left to send")
    p = subprocess.Popen([sys.executable, "-I", str(pathlib.Path(__file__).resolve()), "--request"],
                         stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, start_new_session=True)
    try:
        out, _ = p.communicate(spec, timeout=wait)
    except BaseException as e:
        if p.returncode is None:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
        for f in (p.stdin, p.stdout):
            try:
                f.close()
            except Exception:  # noqa: BLE001
                pass
        try:
            p.wait(timeout=0.9)
        except subprocess.TimeoutExpired:
            pass
        if not isinstance(e, subprocess.TimeoutExpired):
            raise  # an interruption (the run being cancelled), not a timeout
        raise TimeoutError(f"no answer in {wait:.0f} s") from None
    try:
        ans = json.loads(out)
    except ValueError:
        raise OSError(f"request helper failed (exit {p.returncode})") from None
    if ans.get("status") == "http":
        e = urllib.error.HTTPError(path, int(ans["code"]), "", None, None)
        e.detail = str(ans.get("detail") or "")
        raise e
    if ans.get("status") != "ok":
        raise OSError(str(ans.get("error") or "transport failure"))
    return ans.get("value")


ANSWER_MAX = 8 << 20  # bytes of JSON a request may hand back (events of one batch are far smaller)


def _request_helper():
    """The child side of req(): one request with tools/leanfast.py, the outcome as one JSON line on stdout."""
    spec = json.loads(sys.stdin.buffer.read())
    try:
        out = {"status": "ok", "value": lf.request(spec["method"], spec["path"], spec["body"], timeout=spec["timeout"])}
    except urllib.error.HTTPError as e:
        try:
            detail = e.read(2000).decode("utf-8", "replace")
        except Exception:  # noqa: BLE001
            detail = ""
        out = {"status": "http", "code": e.code, "detail": detail}
    except Exception as e:  # noqa: BLE001
        out = {"status": "error", "error": type(e).__name__}
    text = json.dumps(out)
    if len(text) > ANSWER_MAX:  # the parent parses this after the limit: keep it small
        text = json.dumps({"status": "error", "error": f"answer over {ANSWER_MAX} bytes"})
    sys.stdout.write(text); sys.stdout.flush()


def capacity(notes: list, ours: int = 0) -> int:
    """How many files may be sent now (0 = do not send this run). `ours`: the size of a batch of ours just made: then
    only other keys' queued jobs (queued_all - this key's queued; the shadow key is ours alone) mean busy, and a full
    queue of our own does not. Without a per-key count, queued_all beyond `ours` is someone else's."""
    try:
        cap = req("GET", f"/v1/capacity?n={nonce()}", timeout=30, until=WAIT_END[0])
        q, room = int(cap.get("queued_all") or 0), int(cap["room"] if cap.get("room") is not None else 10 ** 6)
        mine = int(cap["queued"]) if cap.get("queued") is not None else None
    except urllib.error.HTTPError as e:
        notes.append(f"capacity: HTTP {e.code}"); return 0
    except Exception as e:  # noqa: BLE001  any transport or shape problem: try next run
        notes.append(f"capacity: {type(e).__name__}"); return 0
    others = (q - mine) if (ours and mine is not None) else (q - ours)
    if others > 0 or (room <= 0 and not ours):
        notes.append(f"server busy: {q} queued, {cap.get('running')} running, room {room}")
        return 0
    return max(room, 1) if ours else room  # our own batch filling the queue is not someone else's


INVALID = (400, 422)             # the gateway's answers for a batch it will never take (bad path, shape)
TOO_BIG = 413                    # body over the limit, or a failed body read: halve; one file alone is tried again later
AGAIN = (408,)                   # with 5xx and transport errors: the answer may be lost, ask again with the same id


def submit(body: dict, notes: list, until: float = float("inf")):
    """POST /v1/batches; returns (batch_id, None) or (None, 'busy' | 'invalid' | 'too_big' | 'error').
    A lost answer (transport error, 408, 5xx) is retried with the same client_batch_id, whatever the queue: the server
    answers a repeated id with the batch it already made ("duplicate": recovered, so one run never makes a batch twice).
    If the retry made the batch only now (no "duplicate") and someone else's jobs are queued meanwhile, it is cancelled
    at once and reported busy (capacity was checked before the first try only). Any other 4xx (auth, routing) is
    'error': the run stops and keeps its files."""
    for i, wait in enumerate((5, 15, 0)):
        if i and time.time() >= until:  # out of time: the files wait for the next run (a batch made anyway expires
            notes.append(f"submit {body['client_batch_id']}: out of time, not retried")  # with its lease)
            return None, "busy"
        try:
            ans = req("POST", "/v1/batches", body, timeout=90, until=until)
            bid = ans.get("batch_id") if isinstance(ans, dict) else None
            if isinstance(bid, str) and bid and not bid_ok(bid):
                notes.append(f"submit {body['client_batch_id']}: unusable batch_id {bid[:40]!r}"); return None, "error"
            if isinstance(bid, str) and bid:
                if i and not ans.get("duplicate") and capacity(notes, ours=len(body["files"])) <= 0:
                    cancel(bid, notes)
                    notes.append(f"submit {body['client_batch_id']}: made only on retry while others queued: cancelled")
                    return None, "busy"
                return bid, None
            notes.append(f"submit {body['client_batch_id']}: no batch_id in the answer"); return None, "error"
        except urllib.error.HTTPError as e:
            detail = getattr(e, "detail", "")
            notes.append(f"submit {body['client_batch_id']}: HTTP {e.code} {detail[:120]}".rstrip())
            try:
                err_field = str(json.loads(detail).get("error") or "")
            except (ValueError, AttributeError):
                err_field = ""
            if e.code in (400, 403) and err_field.startswith("skip_checks"):  # not a shadow key: stop, keep the files
                FATAL.append("the server refuses skip_checks: LEANFAST_SHADOW_KEY_ID is not a shadow key")
                return None, "error"
            if e.code == 429:
                return None, "busy"
            if e.code in INVALID:
                return None, "invalid"
            if e.code == TOO_BIG:
                return None, "too_big"
            if 400 <= e.code < 500 and e.code not in AGAIN:
                return None, "error"
        except Exception as e:  # noqa: BLE001
            notes.append(f"submit {body['client_batch_id']}: {type(e).__name__}")
        if wait:
            if time.time() + wait >= until:  # no time for another try
                notes.append(f"submit {body['client_batch_id']}: out of time, not retried"); return None, "busy"
            nap(wait)
    return None, "error"


def follow(bid: str, keys: set, deadline: float, notes: list) -> dict:
    """{key: result} for every job answered before the deadline; unanswered jobs are cancelled (not in the result)."""
    after, left, got, left_over = 0, set(keys), {}, False
    while left and time.time() < deadline:
        try:
            q = f"after={after}&wait={min(30, max(1, int(deadline - time.time()) - 5))}&n={nonce()}"
            ev = req("GET", f"/v1/batches/{urllib.parse.quote(bid, safe='')}/events?{q}", timeout=50, until=deadline)
            evs, after, done = list(ev.get("events") or []), int(ev.get("next_after", after)), bool(ev.get("batch_done"))
            for e in evs:
                if not isinstance(e, dict) or e.get("type") not in ("job.done", "job.failed"):
                    continue
                d = e.get("data") if isinstance(e.get("data"), dict) else {}
                k = d.get("id")
                if k in left:
                    res = d.get("result") if isinstance(d.get("result"), dict) else {}
                    left.discard(k)
                    got[k] = {**res, "state": d.get("state")}
                    if not_shadow(got[k]):
                        left_over = True
            if left_over:  # the server did not skip the on-main check: stop here, the rest is cancelled below
                break
        except urllib.error.HTTPError as e:
            if e.code not in (408, 429) and 400 <= e.code < 500:
                notes.append(f"events {bid}: HTTP {e.code}, stop following"); break
            nap(min(5, max(0, deadline - time.time()))); continue
        except Exception:  # noqa: BLE001  transport or shape: try again until the deadline
            nap(min(5, max(0, deadline - time.time()))); continue
        if done:
            break
    if left:
        cancel(bid, notes)
    return got


ORPHANS: list = []  # batches whose cancel could not be confirmed: cancelled again by later runs (state "orphans")


def bid_ok(bid) -> bool:
    """A batch id we may put in a request path (from the server's answer or our own state file)."""
    return isinstance(bid, str) and bool(re.fullmatch(r"[A-Za-z0-9_-][A-Za-z0-9._-]{0,127}", bid))


def cancel(bid: str, notes: list, until: float = float("inf")):
    """DELETE a batch of ours. The lease alone is not enough: polling GET /v1/events with the shared key renews the
    leases of all its batches. A cancel that fails is kept and tried again by the next runs."""
    try:
        req("DELETE", f"/v1/batches/{urllib.parse.quote(bid, safe='')}?n={nonce()}", timeout=30, until=until)
    except urllib.error.HTTPError as e:
        if e.code != 404:
            ORPHANS.append({"batch_id": bid, "tries": 1}); notes.append(f"cancel {bid}: HTTP {e.code}, kept to retry")
    except Exception as e:  # noqa: BLE001
        ORPHANS.append({"batch_id": bid, "tries": 1}); notes.append(f"cancel {bid}: {type(e).__name__}, kept to retry")


def retry_orphans(old: list, notes: list, until: float = float("inf")):
    for o in old:
        if not isinstance(o, dict) or not bid_ok(o.get("batch_id")):
            continue
        if until - time.time() < 3:  # out of time (req needs > 2 s): kept as they are for the next run, no try counted
            ORPHANS.append(o); continue
        n = len(ORPHANS)
        cancel(o["batch_id"], notes, until)
        if len(ORPHANS) > n:
            ORPHANS[-1]["tries"] = int(o.get("tries") or 0) + 1
            if ORPHANS[-1]["tries"] > 20:
                notes.append(f"cancel {o['batch_id']}: given up after 20 tries"); ORPHANS.pop()


def bare(it: dict) -> dict:
    return {x: it[x] for x in it if x not in ("content", "sha256")}


def main():
    state_dir, out_dir = pathlib.Path(os.environ["STATE_DIR"]), pathlib.Path(os.environ["OUT_DIR"])
    state = load(state_dir / "live/state.json", {})
    summary = load(state_dir / "live/summary.json", {})
    notes, now, t0 = [], iso(time.time()), time.time()
    max_files, batch_n = env_int("MAX_FILES", 200, 1), min(env_int("BATCH", 50, 1), 100)
    budget = env_int("RUN_BUDGET_S", 3000, 600)
    RUN_END[0] = t0 + budget - 60                                       # git: never past this
    deadline = min(t0 + env_int("WAIT_S", 2400, 1), t0 + budget - 240)  # no new submit or wait past this (cancels after)
    WAIT_END[0] = deadline
    log(f"start: wait budget {int(deadline - t0)} s, run budget {budget} s")
    head = fetch_main()
    log(f"main head {head[:12]}")

    retry_orphans(list(state.get("orphans") or []), notes, min(time.time() + 120, deadline))
    pos, cursor, reset, bad = positives(state, head, notes)
    log(f"{len(pos)} file(s) new on main, backlog {len(state.get('backlog') or [])}")
    queue, overflow = merge_backlog(list(state.get("backlog") or []), pos)
    skipped = [{"when": now, "key": it["key"], "path": it["path"], "why": "backlog overflow"} for it in overflow]
    skipped += [{"when": now, "key": "pos:" + p, "path": p, "why": "file name is not UTF-8"} for p in bad]
    todo, later = queue[:max_files], queue[max_files:]
    rows, keep, k = [], [], 0

    def again(it, why):
        it = {**bare(it), "attempts": it.get("attempts", 0) + 1}
        if it["attempts"] >= ATTEMPTS_MAX:
            skipped.append({"when": now, "key": it["key"], "path": it["path"], "why": f"gave up after {ATTEMPTS_MAX} tries: {why}"})
        else:
            keep.append(it)

    groups = []   # files read and ready, waiting for a submit (a refused batch comes back here halved)
    while todo or groups:
        room = 0 if time.time() >= deadline else capacity(notes)
        if room <= 0 or time.time() >= deadline:
            break
        if not groups:
            if deadline - STOP_S - time.time() < 2:  # no time left to read a chunk: the rest waits for the next run
                break
            chunk, todo = todo[:min(batch_n, room)], todo[min(batch_n, room):]
            prefetch([it["path"] for it in chunk if gateway_path_ok(it["path"])], head, deadline)
            ready, size = [], 0
            for n_read, it in enumerate(chunk):
                if time.time() >= deadline:  # out of time while reading: the rest waits for the next run
                    todo[:0] = chunk[n_read:]
                    break
                if not gateway_path_ok(it["path"]):
                    skipped.append({"when": now, "key": it["key"], "path": it["path"], "why": "outside the server's path limits"})
                    continue
                try:
                    c = content_of(it, head, deadline)
                except OutOfTime:  # cut by the deadline, not the file's fault: no try counted
                    todo[:0] = chunk[n_read:]
                    break
                except Retry as e:
                    notes.append(f"{it['key']}: {e}"); again(it, str(e)); continue
                if c is None:
                    notes.append(f"{it['key']}: not on main any more, not sent"); continue
                if len(c.encode()) > MAX_FILE_BYTES:
                    skipped.append({"when": now, "key": it["key"], "path": it["path"], "why": "over the server's size limit"})
                    continue
                if ready and size + len(c.encode()) > BATCH_BYTES:  # the batch is full: this file and the rest next
                    todo[:0] = chunk[n_read:]
                    break
                size += len(c.encode())
                ready.append({**it, "content": c, "sha256": hashlib.sha256(c.encode()).hexdigest()})
            if ready:
                groups.append(ready)
            continue
        g = groups.pop(0)
        if len(g) > room:
            groups.insert(0, g[room:]); g = g[:room]
        k += 1
        tag = f"shadow-{os.environ.get('RUN_ID', 'local')}-{os.environ.get('RUN_ATTEMPT', '1')}-{k}"
        body = {"oma_commit": head, "client_batch_id": tag, "skip_checks": ["shortest"],
                "order": int(time.time() * 1000) * 1000 + ORDER_BEHIND,
                "lease_s": LEASE_S, "files": [{"id": it["key"], "path": it["path"], "content": it["content"]} for it in g]}
        log(f"submit {tag}: {len(g)} file(s)")
        bid, err = submit(body, notes, deadline)
        if err in ("invalid", "too_big") and len(g) > 1:  # find the file the server refuses: halve (capacity re-checked)
            groups[:0] = [g[:len(g) // 2], g[len(g) // 2:]]
            continue
        if err == "too_big":  # one file: a size refusal or a failed body read; tried again next run (ATTEMPTS_MAX)
            again(g[0], "HTTP 413")
            continue
        if err == "invalid":
            skipped.append({"when": now, "key": g[0]["key"], "path": g[0]["path"], "why": "refused by the server (HTTP 4xx)"})
            continue
        if err:  # busy or unreachable: everything left waits for the next run
            keep.extend(bare(it) for it in g)
            break
        got = follow(bid, {it["key"] for it in g}, deadline, notes)
        log(f"batch {bid}: {len(got)} of {len(g)} answered")
        foreign = [k2 for k2, r in got.items() if not_shadow(r)]
        if foreign:  # verdicts that are not shadow verdicts (the on-main check was not skipped): never counted
            FATAL.append(f"{len(foreign)} answer(s) without parity \"shadow\": the server did not skip the on-main check")
            keep.extend(bare(it) for it in g)
            break
        for it in g:
            r = got.get(it["key"])
            if r is None or cancelled(r):
                keep.append(bare(it)); continue  # unanswered or cancelled: next run, not counted
            if r.get("parity") != "shadow":  # a fault the gateway wrote itself (timeout, crash): counted as a try
                again(it, f"fault without parity shadow: {str(r.get('reason') or '')[:80]}"); continue
            v = r.get("verdict") if r.get("verdict") in ("accepted", "rejected") else "fault"
            row = {"when": now, "run": os.environ.get("RUN_ID"), "oma_commit": head, "path": it["path"],
                   "sha256": it["sha256"], "official": "accepted", "leanfast": v,
                   "reason": str(r.get("reason") or "")[:300], "elapsed_ms": r.get("elapsed_ms")}
            if v == "rejected":
                row["log"] = str(r.get("log") or "")[-1500:]
            rows.append(row)
    keep.extend(bare(it) for grp in groups for it in grp)
    keep.extend(bare(it) for it in todo)

    backlog, overflow2 = merge_backlog(keep, later)
    skipped += [{"when": now, "key": it["key"], "path": it["path"], "why": "backlog overflow"} for it in overflow2]
    run = {"when": now, "run": os.environ.get("RUN_ID"), "oma_commit": head, "new": len(pos),
           "answered": len(rows), "backlog": len(backlog), "skipped": len(skipped), "wall_s": round(time.time() - t0, 1),
           "notes": notes[:20]}
    new_summary = add_summary(summary, rows, skipped, run, reset)
    new_state = {"cursor": cursor, "backlog": backlog, "orphans": ORPHANS, "updated": now}

    live = out_dir / "live"; live.mkdir(parents=True, exist_ok=True)
    (live / "state.json").write_text(json.dumps(new_state, indent=1) + "\n", encoding="utf-8")
    (live / "summary.json").write_text(json.dumps(new_summary, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    (live / f"rows-{now[:10]}.jsonl").write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows), encoding="utf-8")

    m = {}
    for r in rows:
        c = classify(r["official"], r["leanfast"]); m[c] = m.get(c, 0) + 1
    for r in rows:
        if r["leanfast"] == "rejected":
            print(f"::warning title=leanfast false reject::{esc(r['path'])} (on main at {head[:12]}) rejected by leanfast: {esc(flat(r['reason'], 150))}",
                  file=sys.stderr)
    if skipped:
        print(f"::warning title=leanfast shadow::{len(skipped)} file(s) skipped this run (see live/summary.json)", file=sys.stderr)
    t = sorted(r["elapsed_ms"] for r in rows if isinstance(r.get("elapsed_ms"), (int, float)))
    print(f"### leanfast live shadow, {now}\n")
    print(f"main `{head[:12]}`; new on main: {len(pos)}; answered {len(rows)}; backlog {len(backlog)}; skipped {len(skipped)}\n")
    print("| this run | files |\n|---|---|")
    for c in sorted(m):
        print(f"| {c} | {m[c]} |")
    if t:
        print(f"\nleanfast time per file: p50 {t[len(t) // 2] / 1000:.1f} s, p95 {t[min(len(t) - 1, int(len(t) * 0.95))] / 1000:.1f} s")
    print(f"\nall runs since {md(new_summary['since'])}: false-reject rate {md(new_summary['false_reject_rate'])}, "
          f"matrix {md(json.dumps(new_summary['matrix'], sort_keys=True))}")  # stored data: escaped too
    for note in notes[:20]:
        print(f"- {md(note)}")
    log(f"done: {len(rows)} answered, backlog {len(backlog)}, skipped {len(skipped)}")
    if FATAL:
        for f in FATAL:
            print(f"::error title=leanfast shadow::{esc(f)} (files kept for the next run)", file=sys.stderr)
        (out_dir / "FATAL").write_text("\n".join(FATAL) + "\n", encoding="utf-8")  # the workflow fails after publishing


if __name__ == "__main__":
    if sys.argv[1:] == ["--request"]:
        _request_helper()
    else:
        main()
