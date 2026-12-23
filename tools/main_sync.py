#!/usr/bin/env python3
"""The site's index of main (lib/mainindex.ts), the batch job's side: what to send the site so its index goes from the
commit it records (BASE) to main as fetched (COMMIT). tools/site_batch.sh (main_sync) runs it after its fetch of main
and sends each chunk it writes through POST /api/queue {action: "main_sync"}, in order.

  main_sync.py WS COMMIT BASE|- OUTDIR SYNC_ID OBSERVED_AT [EXPECT|- [EXPECT_SYNC EXPECT_SEQ]]
      -> OUTDIR/0001.json, 0002.json, ...: the bodies (no token), in order; prints their number.
         BASE "-": a full load (the first chunk begins a new index; EXPECT, the commit the job read as recorded, "-" for
         none, is the site's precondition for it; EXPECT_SYNC EXPECT_SEQ, the stale sync in progress it takes over, as the
         job read it: the site lets only that very sync be taken over). SYNC_ID: this sync's id (every chunk carries it
         and its number, seq: the site applies a chunk only after the one before it, and answers a chunk already applied
         "ok" again, applying it once). OBSERVED_AT: when the job observed COMMIT on main (its fetch), ISO UTC: the
         index's freshness counts from it.
  MAIN_SYNC_MAX_CALLS (1-9, a delta only): more calls than that even with every length unknown: the count printed,
    exit 4, nothing planned, no blob read or fetched.
  MAIN_SYNC_DEADLINE (epoch seconds): no fetch of blobs is started after it, none runs past it (the files whose bytes
  are not read by then are sent with normLen null).
  MAIN_SYNC_ADDED_INDEX: the batch job's first-addition index of COMMIT (tools/site_batch.sh added_index: "<path>\t<commit>
  \t<epoch>" lines, the oldest first-parent addition of every statements/ and reductions/ path over main's whole
  history, after its first line "#oma-added complete"); unset, unreadable, or not complete (a shallow clone's, "#oma-added
  partial ..."): every addedAt is null (unknown).
  MAIN_SYNC_BACKFILL (a delta only): "<path>\t<blob>" lines, proofs the site holds with normLen null (main_state's
  unknownLens); those still on COMMIT with that blob whose length can now be read are sent again with it. Read (and
  fetched) only after the delta's own proofs, in batches of their own, with the time then left.

The caller makes sure BASE is on COMMIT's first-parent chain (tools/site_batch.sh main_relation). From the trees, as the
job's other checks read them (tools/site_batch.sh on_tree): in the job's blob-less clone, ls-tree and diff-tree on trees
fetch nothing (every read-only git call here runs with GIT_NO_LAZY_FETCH=1); no rename detection (it reads blobs).
  - the files: every regular file (mode 100644/100755, a blob: never a symlink or a submodule) statements/,
    reductions/, proofs/ <id>.lean on COMMIT (tools/site_batch.sh SUB_RE), the same predicate for a full load and a
    delta; a delta is `diff-tree -r --no-renames BASE COMMIT`: files new to the index (added, or a symlink become a
    file) and changed ones are sent (upserts, the whole row), those that left it removed
  - addedAt (statements/ and reductions/): from MAIN_SYNC_ADDED_INDEX, for EVERY path sent, in a delta as in a full load
    (never from the delta's own interval: a path added and removed between two syncs and added again keeps its first
    time): the committer time of the oldest first-parent commit that added it, as the job's filed-early check reads it
    (tools/site_batch.sh reached_main). Null (UNKNOWN: the site decides nothing on it) when the index is not there, is not
    marked complete (read from a shallow history), does not list the path, or that commit is where a shallow history
    begins. Proofs: null (no decision uses a proof's).
    The site writes what each load sends; nothing is kept from an earlier load.
  - normLen: proofs/ only (the shortest-proof rule; tools/prooflen.py, the file read as batch_check.sh reads it), cached
    by blob id in the clone (oma-normlen.<prooflen.py's hash>.tsv, rewritten whole and atomically, a line without its
    newline never believed). The blobs in the clone are found without fetching (rev-list --missing=print, bounded) and read and
    cached first; the others (a partial clone) are fetched in batches of MAIN_SYNC_FETCH_BATCH (1000), each read and
    cached as it arrives, each fetch at most 60 s, until MAIN_SYNC_DEADLINE or 3 failed batches in a row. A blob that
    cannot be read (or reads short, or is not a blob) is sent with normLen null: the site then refuses nothing on its
    length (and lists it in unknownLens, for a later backfill). Statements and reductions: null.
  - facts (on the LAST chunk only, "facts"; lib/mainindex.ts MainFacts): what the site's admission of the accept lane's
    files (lib/acceptadmit.ts) reads of COMMIT's tree, kept per commit in its main_sync_hist. From ls-tree on COMMIT (trees
    only, no fetch): landStop (LAND_STOP_FILE is in the tree: tools/site_batch.sh land_stop_at), rules (the blob of each
    RULE_FILES path, null when absent: tools/site_batch.sh proof_rules); and flagged (the keys of "flagged" in each
    REVIEW_FILES file present, as tools/batch_lib.sh flags_of reads them), only when every such file's blob is already
    in the clone (never fetched: GIT_NO_LAZY_FETCH) and reads as JSON with an object (or no) "flagged"; else left out,
    and the site defers what needs it. No facts at all when ls-tree fails. Nothing else in the sync depends on them.
    Bounded (review r7 P2: 5,000 ids of 128 characters were 655 KB on the last chunk, past what the site reads): flagged
    only within FLAGGED_MAX ids and FLAGGED_MAX_BYTES of compact JSON (lib/mainindex.ts MAIN_FLAGGED_MAX_BYTES, which the
    site checks again), else left out (unknown: the site defers a new proof, never credits it); and the facts go on the
    last chunk only when it has room for them within BYTES, else on a chunk of their own after it, with no entries.
Chunks: at most MAX entries (MAIN_SYNC_MAX is 2,000) and BYTES of JSON (the site reads at most 512,000 bytes a call).
"""
import hashlib, io, json, os, re, signal, subprocess, sys, tempfile, threading, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prooflen  # noqa: E402

SUB_RE = re.compile(r"^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
DIRS = ["statements", "reductions", "proofs"]
MAX = int(os.environ.get("MAIN_SYNC_CHUNK", "1500"))
BYTES = int(os.environ.get("MAIN_SYNC_BYTES", "400000"))
FETCH_BATCH = max(1, int(os.environ.get("MAIN_SYNC_FETCH_BATCH", "1000")))
FETCH_MAX_S = 60          # one batch's fetch at most
FETCH_FAILS_MAX = 3       # failed batches in a row: no more fetching
BACKFILL_MAX = 500        # proofs of unknown normLen read again in one delta
NO_LAZY = {"GIT_NO_LAZY_FETCH": "1"}   # (a missing object is an error, never fetched one by one)
LAND_STOP_FILE = ".github/land-audit-stop"                        # tools/site_batch.sh LAND_STOP_FILE
RULE_FILES = ["tools/lint.py", "tools/large_proofs.txt"]          # tools/site_batch.sh proof_rules (lib/mainindex.ts MAIN_RULE_FILES)
REVIEW_FILES = ["content/open_review.json", "content/community_review.json"]   # tools/batch_lib.sh flags_of
FLAGGED_MAX = 5000                                                 # lib/mainindex.ts MAIN_FLAGGED_MAX
FLAGGED_MAX_BYTES = 200000                                         # lib/mainindex.ts MAIN_FLAGGED_MAX_BYTES
FLAG_RE = re.compile(r"^[A-Za-z0-9_.'-]{1,128}$")


GRACE_S = 2               # TERM to a stopped call's process group, then KILL this long after
GROUPS = set()            # the process groups of the calls running now (stopped with this process: on_term)


def stop_group(pgid, grace=GRACE_S, proc=None):
    """TERM to the whole process group, then KILL once it is still there after GRACE (bounded). PROC, the group's leader
    (this process's child): reaped as soon as it ends, so the group is seen gone once its last process is (an unreaped
    leader would keep it "there" for the whole grace)."""
    for sig, wait in ((signal.SIGTERM, grace), (signal.SIGKILL, 0)):
        if proc is not None: proc.poll()
        try: os.killpg(pgid, sig)
        except (ProcessLookupError, PermissionError): return
        end = time.time() + wait
        while time.time() < end:
            if proc is not None: proc.poll()
            try: os.killpg(pgid, 0)
            except (ProcessLookupError, PermissionError): return
            time.sleep(0.05)


def on_term(signum, _frame):
    """Stopped (tools/site_batch.sh run_grp or ms_bounded: TERM): the calls' process groups, which are not this one's,
    stopped too (TERM, then KILL), never left running after it."""
    for g in list(GROUPS): stop_group(g, 1)
    os._exit(128 + signum)


def run(cmd, inp=None, timeout=None, env=None):
    """cmd in a session (so a process group) of its own: a fetch's remote helper (git-remote-https), or anything else it
    starts, is in that group. At TIMEOUT the whole group is stopped (TERM, then KILL after GRACE_S), and so is anything of
    the group still there once cmd ends; subprocess.TimeoutExpired then. CalledProcessError on a non-zero status."""
    p = subprocess.Popen(cmd, stdin=subprocess.PIPE if inp is not None else subprocess.DEVNULL, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, env=env, start_new_session=True)
    GROUPS.add(p.pid)
    try:
        try:
            out, err = p.communicate(inp, timeout=timeout)
        except subprocess.TimeoutExpired:
            stop_group(p.pid, proc=p)
            p.communicate()
            raise
        stop_group(p.pid, proc=p)   # (a helper cmd left behind: none, normally)
    finally:
        GROUPS.discard(p.pid)
        if p.poll() is None: p.kill(); p.wait()
    if p.returncode: raise subprocess.CalledProcessError(p.returncode, cmd, out, err)
    return out


def git(ws, *args, inp=None, lazy=False, timeout=None):
    """git in WS; read-only calls never fetch a missing object (GIT_NO_LAZY_FETCH) unless lazy (a fetch itself)."""
    return run(["git", "-C", ws, *args], inp=inp, timeout=timeout, env={**os.environ, **({} if lazy else NO_LAZY)})


def iso(epoch):
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(int(epoch)))


def deadline():
    try: return float(os.environ.get("MAIN_SYNC_DEADLINE", "0")) or None
    except ValueError: return None


def left(end):
    return None if end is None else end - time.time()


def shallow_commits(ws):
    p = git(ws, "rev-parse", "--git-path", "shallow").decode().strip()
    p = p if os.path.isabs(p) else os.path.join(ws, p)
    try:
        with open(p) as f: return {x.strip() for x in f if x.strip()}
    except FileNotFoundError:
        return set()


def member(mode, typ, path):
    """The one predicate of the index: a regular file (a blob, mode 100644 or 100755) at a submission path."""
    return typ == "blob" and mode.startswith("100") and bool(SUB_RE.match(path))


COMPLETE = "#oma-added complete\n"   # (tools/site_batch.sh added_index: read from main's whole first-parent history)


def added_index(path, shallow):
    """{path: ISO time or None} from the job's first-addition index (tools/site_batch.sh added_index); None: no index, or
    one not read from main's whole first-parent history (its first line is not COMPLETE: a shallow clone's, where a path
    added, removed and added again may have its first addition cut off): every addedAt unknown. A path whose first
    addition is where a shallow history begins: None (maybe earlier; cannot happen in a complete index)."""
    if not path: return None
    out = {}
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            if f.readline() != COMPLETE: return None
            for line in f:
                if not line.endswith("\n"): break   # (a line cut short is not believed)
                p = line[:-1].split("\t")
                if len(p) != 3 or not SUB_RE.match(p[0]) or not SHA_RE.match(p[1]) or not p[2].isdigit(): continue
                out[p[0]] = None if p[1] in shallow else iso(int(p[2]))
    except OSError:
        return None
    return out


def files_of(ws, commit, paths=None):
    """{path: blob} of every file of the index on COMMIT (or of these paths only)."""
    out = {}
    for line in git(ws, "ls-tree", "-r", "-z", commit, "--", *(paths or DIRS)).decode("utf-8", "replace").split("\0"):
        if not line: continue
        meta, path = line.split("\t", 1)
        mode, typ, oid = meta.split()
        if member(mode, typ, path): out[path] = oid
    return out


def delta(ws, base, commit):
    """({path: blob} new to the index, {path: blob} changed, [path] removed) from BASE to COMMIT."""
    new, changed, removed = {}, {}, []
    raw = git(ws, "diff-tree", "-r", "-z", "--no-renames", base, commit, "--", *DIRS).decode("utf-8", "replace").split("\0")
    i = 0
    while i + 1 < len(raw):
        meta, path = raw[i], raw[i + 1]; i += 2
        if not meta.startswith(":"): continue
        old_mode, new_mode, _, new_oid, status = meta[1:].split()
        was = member(old_mode, "blob", path) and status[0] != "A"
        now = status[0] != "D" and member(new_mode, "blob", path)
        if now: (changed if was else new)[path] = new_oid
        elif was: removed.append(path)
    return new, changed, removed


def cache_path(ws):
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "prooflen.py"), "rb") as f:
        h = hashlib.sha256(f.read()).hexdigest()[:12]
    d = git(ws, "rev-parse", "--git-dir").decode().strip()
    return os.path.join(d if os.path.isabs(d) else os.path.join(ws, d), f"oma-normlen.{h}.tsv")


def load_cache(path):
    """{blob: normLen}; a line that does not end with its newline (a write cut short) is not believed."""
    out = {}
    try:
        with open(path) as f:
            for line in f:
                if not line.endswith("\n"): break
                p = line[:-1].split("\t")
                if len(p) == 2 and SHA_RE.match(p[0]) and p[1].isdigit(): out[p[0]] = int(p[1])
    except OSError:
        pass
    return out


def save_cache(path, got):
    """The cache with these lengths added, published whole (a temporary file renamed over it: never half-written)."""
    if not got: return
    try:
        merged = {**load_cache(path), **got}
        fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), prefix=".oma-normlen.")
        try:
            with os.fdopen(fd, "w") as f: f.write("".join(f"{b}\t{n}\n" for b, n in sorted(merged.items())))
            os.replace(tmp, path)
        except BaseException:
            try: os.unlink(tmp)
            except OSError: pass
            raise
    except OSError:
        pass


def in_clone(ws, commit, blobs, end):
    """(the blobs in the clone, the ones not in it): blobs of COMMIT's proofs/, the tree walked once with --missing=print
    (no fetch, within FETCH_MAX_S and END). None when that fails. (Not `cat-file --batch-check`: with lazy fetches off, it
    stops at the first blob a partial clone lacks instead of saying "missing".)"""
    if not blobs: return [], []
    t = left(end)
    if t is not None and t < 1: return None   # (past the deadline: no walk begun)
    tm = min(FETCH_MAX_S, t) if t is not None else FETCH_MAX_S
    try:
        tree = git(ws, "rev-parse", "--verify", "-q", commit + ":proofs", timeout=tm).decode().strip()
    except subprocess.CalledProcessError:
        return [], list(blobs)   # (no proofs/: none of them is there)
    except (subprocess.TimeoutExpired, OSError):
        return None
    try:
        out = git(ws, "rev-list", "--objects", "--no-object-names", "--missing=print", "--no-walk", tree, timeout=tm)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired, OSError):
        return None
    missing = {x[1:] for x in out.decode().split() if x.startswith("?")}
    return [b for b in blobs if b not in missing], [b for b in blobs if b in missing]


def read_blobs(ws, want, end):
    """{blob: normLen} of these blobs, each read checked: its id, a blob, its whole size and the newline after it; one the
    clone lacks is skipped; at the first answer that is not that, the reading stops (the rest are left out: null). Never
    past END (the reading is killed then)."""
    out = {}
    if not want: return out
    t = left(end)
    if t is not None and t <= 0: return out
    p = subprocess.Popen(["git", "-C", ws, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.DEVNULL, env={**os.environ, **NO_LAZY}, start_new_session=True)
    GROUPS.add(p.pid)
    timer = threading.Timer(t, stop_group, (p.pid, GRACE_S, p)) if t is not None else None
    if timer: timer.daemon = True; timer.start()
    def feed():   # (from a thread: written all at once, the two pipes would fill and wait on each other)
        try: p.stdin.write(("\n".join(want) + "\n").encode()); p.stdin.close()
        except (OSError, ValueError): pass
    threading.Thread(target=feed, daemon=True).start()
    try:
        for oid in want:
            if end is not None and time.time() > end: break
            head = p.stdout.readline().split()
            if len(head) == 2 and head[0] == oid.encode() and head[1] == b"missing": continue
            if len(head) != 3 or head[0] != oid.encode() or head[1] != b"blob" or not head[2].isdigit(): break
            size = int(head[2])
            data = p.stdout.read(size)
            if len(data) != size or p.stdout.read(1) != b"\n": break
            # as tools/prooflen.py length() reads a file: UTF-8, errors replaced, universal newlines
            text = io.TextIOWrapper(io.BytesIO(data), encoding="utf-8", errors="replace").read()
            out[oid] = len(prooflen.strip(text))
    finally:
        if timer: timer.cancel()
        try: p.stdout.close()
        except OSError: pass
        stop_group(p.pid, 0.5, p)
        GROUPS.discard(p.pid)
        p.wait()
    return out


def norm_lens(ws, commit, blobs, end=None):
    """{blob: normLen} for these blobs (proofs/, in this order of priority); those that cannot be read in time are left
    out (null). The cache first, then the blobs already in the clone (read and cached before any fetch), then the others
    fetched a batch at a time, each batch read and cached as it arrives."""
    want = list(dict.fromkeys(blobs))
    if not want: return {}
    cpath = cache_path(ws)
    cache = load_cache(cpath)
    out = {b: cache[b] for b in want if b in cache}
    need = [b for b in want if b not in out]
    if not need: return out
    seen = in_clone(ws, commit, need, end)
    if seen is None: return out   # (what the clone holds is not known: nothing read, nothing fetched)
    have, absent = seen
    got = read_blobs(ws, have, end)
    out.update(got); save_cache(cpath, got)
    if not absent: return out
    try:
        promisor = git(ws, "config", "--get", "remote.origin.promisor").strip() == b"true"
    except subprocess.CalledProcessError:
        promisor = False   # (unset: not a partial clone)
    if not promisor: return out
    # only the blobs not in the clone, in batches, while there is time (what git does for its own lazy fetches, in one
    # request a batch); a batch that fails is skipped, three in a row end the fetching
    fails = 0
    for i in range(0, len(absent), FETCH_BATCH):
        t = left(end)
        if t is not None and t < 5: break
        batch = absent[i:i + FETCH_BATCH]
        try:
            # (as tools/site_batch.sh SYNC_FETCH: no commit graph, no gc or maintenance, no FETCH_HEAD, no ref
            # written: no lock of a ref or of the commit graph taken, none left if stopped)
            git(ws, "-c", "fetch.negotiationAlgorithm=noop", "-c", "fetch.writeCommitGraph=false", "-c", "gc.auto=0",
                "-c", "maintenance.auto=false", "fetch", "-q", "--no-tags", "--no-write-fetch-head", "--refmap=",
                "--recurse-submodules=no", "--filter=blob:none", "--stdin", "origin",
                inp="\n".join(batch).encode() + b"\n", lazy=True,
                timeout=min(FETCH_MAX_S, max(1, t - 2)) if t is not None else FETCH_MAX_S)
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired, OSError):
            fails += 1
            if fails >= FETCH_FAILS_MAX: break
            continue
        fails = 0
        got = read_blobs(ws, batch, end)
        out.update(got); save_cache(cpath, got)
    return out


def read_backfill(path):
    """[(path, blob)] of MAIN_SYNC_BACKFILL (proofs only, at most BACKFILL_MAX)."""
    out = []
    if not path: return out
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            for line in f:
                if not line.endswith("\n"): break
                p = line[:-1].split("\t")
                if len(p) == 2 and p[0].startswith("proofs/") and SUB_RE.match(p[0]) and SHA_RE.match(p[1]): out.append((p[0], p[1]))
                if len(out) >= BACKFILL_MAX: break
    except OSError:
        pass
    return out


def plan(ws, commit, base, end=None, index_file=None, backfill=()):
    commit = git(ws, "rev-parse", "--verify", commit + "^{commit}").decode().strip()
    shallow = shallow_commits(ws)
    first = added_index(index_file, shallow)
    again = {}
    if base:
        base = git(ws, "rev-parse", "--verify", base + "^{commit}").decode().strip()
        new, changed, removed = delta(ws, base, commit)
        files = {**new, **changed}
        # (the backfill: proofs the site holds with no length, still there with the same blob, not sent anyway)
        cand = [(p, b) for p, b in backfill if p not in files and p not in removed]
        if cand:
            on = {}
            for i in range(0, len(cand), 200): on.update(files_of(ws, commit, [p for p, _ in cand[i:i + 200]]))
            again = {p: b for p, b in cand if on.get(p) == b}
    else:
        files, removed = files_of(ws, commit), []
    proofs = [b for p, b in sorted(files.items()) if p.startswith("proofs/")]
    # (the delta's own proofs first, in batches of their own; the backfill only with the time then left)
    lens = norm_lens(ws, commit, proofs, end)
    rest = sorted(set(again.values()) - set(proofs))
    if rest: lens.update(norm_lens(ws, commit, rest, end))
    added = []
    for path in sorted(files):
        b = files[path]
        at = None if first is None or path.startswith("proofs/") else first.get(path)
        added.append({"path": path, "blob": b, "normLen": lens.get(b) if path.startswith("proofs/") else None, "addedAt": at})
    for path in sorted(again):
        if again[path] in lens:
            added.append({"path": path, "blob": again[path], "normLen": lens[again[path]], "addedAt": None})
    return commit, base, added, sorted(removed)


def delta_calls(ws, commit, base, index_file=None):
    """The calls a delta from BASE to COMMIT takes at least, sized before any blob is read or fetched: its entries with
    every normLen unknown (null, the shortest), no backfill and no facts (each only adds to it)."""
    commit = git(ws, "rev-parse", "--verify", commit + "^{commit}").decode().strip()
    base = git(ws, "rev-parse", "--verify", base + "^{commit}").decode().strip()
    first = added_index(index_file, shallow_commits(ws))
    new, changed, removed = delta(ws, base, commit)
    files = {**new, **changed}
    added = [{"path": p, "blob": files[p], "normLen": None,
              "addedAt": None if first is None or p.startswith("proofs/") else first.get(p)} for p in sorted(files)]
    return len(chunks(commit, base, added, sorted(removed)))


def facts(ws, commit, end=None):
    """The facts of COMMIT's tree for the site (see above), or None when its tree cannot be listed. Bounded: each git
    call at most FETCH_MAX_S and never past END; nothing fetched."""
    def tm():
        t = left(end)
        return FETCH_MAX_S if t is None else max(0.5, min(FETCH_MAX_S, t))
    try:
        out = git(ws, "ls-tree", "-z", commit, "--", LAND_STOP_FILE, *RULE_FILES, *REVIEW_FILES, timeout=tm()).decode()
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired, OSError, UnicodeDecodeError):
        return None
    ent = {}
    for rec in out.split("\0"):
        meta, tab, path = rec.partition("\t")
        parts = meta.split()
        if tab and len(parts) == 3: ent[path] = parts   # (mode, type, object)
    f = {"landStop": LAND_STOP_FILE in ent,
         "rules": {p: (ent[p][2] if p in ent and ent[p][1] == "blob" else None) for p in RULE_FILES}}
    flagged = set()
    for p in REVIEW_FILES:
        if p not in ent: continue   # (not in that tree: nothing flagged there)
        try:
            if ent[p][1] != "blob": raise ValueError("not a blob")
            j = json.loads(git(ws, "cat-file", "blob", ent[p][2], timeout=tm()))
            if not isinstance(j, dict): raise ValueError("not an object")
            fl = j.get("flagged")
            if fl is None or fl is False: fl = {}   # (jq's .flagged // {})
            if not isinstance(fl, dict): raise ValueError("flagged is not an object")
            flagged.update(fl.keys())
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired, OSError, ValueError):
            flagged = None
            break
    if flagged is not None and len(flagged) <= FLAGGED_MAX and all(FLAG_RE.match(x) for x in flagged):
        fl = sorted(flagged)
        # (the byte budget, on the compact JSON as sent and as the site measures it: past it, left out, unknown)
        if len(json.dumps(fl, separators=(",", ":"))) <= FLAGGED_MAX_BYTES: f["flagged"] = fl
    return f


def chunks(commit, base, added, removed, sync_id="", observed_at="", expect=None, expect_sync=None, facts=None):
    entries = [("removed", p) for p in removed] + [("added", e) for e in added]
    out, cur, size = [], {"removed": [], "added": []}, 0
    for kind, e in entries:
        n = len(json.dumps(e)) + 1
        if cur["removed"] or cur["added"]:
            if len(cur["removed"]) + len(cur["added"]) >= MAX or size + n > BYTES:
                out.append(cur); cur, size = {"removed": [], "added": []}, 0
        cur[kind].append(e); size += n
    out.append(cur)   # (an empty delta is one empty chunk: it confirms the index as of now)
    # (the facts on the last chunk when it has room for them within BYTES; else on a chunk of their own, no entries)
    if facts is not None and (cur["removed"] or cur["added"]) and size + len(json.dumps(facts)) + 12 > BYTES:
        out.append({"removed": [], "added": []})
    bodies = []
    for i, c in enumerate(out):
        b = {"action": "main_sync", "commit": commit, "base": base, "syncId": sync_id, "seq": i + 1, "observedAt": observed_at,
             "added": c["added"], "removed": c["removed"], "reset": base is None and i == 0, "more": i < len(out) - 1}
        if base is None and i == 0:
            b["expect"] = expect
            b["expectSync"] = expect_sync
        if facts is not None and i == len(out) - 1:
            b["facts"] = facts
        bodies.append(b)
    return bodies


def main():
    for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP): signal.signal(sig, on_term)
    a = sys.argv[1:]
    if len(a) not in (6, 7, 9):
        sys.exit("usage: main_sync.py WS COMMIT BASE|- OUTDIR SYNC_ID OBSERVED_AT [EXPECT|- [EXPECT_SYNC EXPECT_SEQ]]")
    ws, commit, base, outdir, sync_id, observed = a[:6]
    expect = a[6] if len(a) >= 7 and a[6] != "-" else None
    expect_sync = None
    if len(a) == 9 and a[7] != "-":
        if not re.match(r"^[A-Za-z0-9_-]{8,64}$", a[7]) or not re.match(r"^[1-9][0-9]{0,8}$", a[8]):
            sys.exit("EXPECT_SYNC EXPECT_SEQ: a sync id and its last chunk, or - -")
        expect_sync = {"syncId": a[7], "seq": int(a[8])}
    if not re.match(r"^[A-Za-z0-9_-]{8,64}$", sync_id): sys.exit("SYNC_ID: 8 to 64 of A-Z a-z 0-9 _ -")
    if not re.match(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$", observed): sys.exit("OBSERVED_AT: YYYY-MM-DDTHH:MM:SSZ")
    if expect is not None and not SHA_RE.match(expect): sys.exit("EXPECT: 40 hex or -")
    base = None if base == "-" else base
    # MAIN_SYNC_MAX_CALLS (1-9, a delta only): a delta that takes more calls than that even before any length is read
    # is not planned: its count is printed and the exit is 4, before any blob is fetched (tools/site_batch.sh leaves it
    # to --main-sync)
    cap = os.environ.get("MAIN_SYNC_MAX_CALLS", "")
    if base and re.fullmatch(r"[1-9]", cap):
        n = delta_calls(ws, commit, base, os.environ.get("MAIN_SYNC_ADDED_INDEX") or None)
        if n > int(cap):
            print(n, flush=True)
            sys.exit(4)
    commit, base, added, removed = plan(ws, commit, base, deadline(), os.environ.get("MAIN_SYNC_ADDED_INDEX") or None,
                                        read_backfill(os.environ.get("MAIN_SYNC_BACKFILL")) if base else ())
    bodies = chunks(commit, base, added, removed, sync_id, observed, expect, expect_sync, facts(ws, commit, deadline()))
    os.makedirs(outdir, exist_ok=True)
    for i, b in enumerate(bodies, 1):
        with open(os.path.join(outdir, f"{i:04d}.json"), "w") as f: json.dump(b, f, separators=(",", ":"))
    print(len(bodies))


if __name__ == "__main__":
    main()
