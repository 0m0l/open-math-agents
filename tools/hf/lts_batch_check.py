#!/usr/bin/env python3
"""Left to Solve batch Lean checker for Hugging Face Jobs (v4: sandboxed; benchmark build, not wired into production).

v4: every lint and check runs inside lts_sandbox.py (next to this file; see SANDBOX.md): a fresh unprivileged uid per
phase, Landlock (filesystem: read-only toolchain/cache/main snapshot, writable only its own out/, home/ and fc/ dirs;
no TCP; abstract-socket and signal scopes), seccomp (no socket(), no io_uring, no ptrace, ...), no_new_privs and
rlimits. The job refuses to check anything if the sandbox does not come up (fail closed), unless --no-sandbox is given
(trusted, merged input only). Leftover processes of a check are killed by uid, not only by session.

Witness mode (--witness; tools/hf/DESIGN.md §2-§4, off by default): the job secret LTS_WITNESS_KEY is popped from the
environment first and handed only to tools/hf/hf_witness.py over a pipe (H1); the modules the checks import are
prebuilt from main in their own sandbox phase into a root-owned, read-only project (H3), which is the checks' template
and the replay's search path (H6: replay.json `search_path`, every lib dir `lake env` reads plus the toolchain's); the
two controls pinned by the campaign context (`context.controls`) run first, the negative one a file that compiles and
that the replay must refuse (H5); after each case's final check the witness gets {body, lint, verdict, olean, deps}
(H4), and at the end it signs once (witness.wire, records.jsonl next to --out). The paths the runtime spec measures
are the root-owned copies: <work>/hfw/hf_witness.py, <work>/hfw/hf_replay.lean, <work>/sbx/lts_sandbox.py.

One job restores the warm Lean tree once (toolchain + Mathlib + pinned formal-conjectures, from the private bucket
Left-To-Solve/lean-audit-staging), takes a snapshot of main at one pinned commit, and checks many proof files in
parallel. Every file is judged by the repository's OWN checker, unchanged, from that pinned main: tools/check.sh,
which runs tools/lint.py, tools/oma_stage.lean, tools/oma_guard.lean, tools/oma_audit.lean, `lake build` and
`lake env lean`, and the axiom audit. This script only reproduces what tools/batch_check.sh does around check.sh
(prepare / lint_in_sandbox / sandbox / needs_solo_retry), minus the parts that need Linux namespaces, which HF Jobs
containers do not allow (no bubblewrap, no unshare): see README.md "Differences from production" and SANDBOX.md.

Input  (--inputs FILE, JSON Lines, one object per file):
          {"path": "proofs/<id>.lean", "git_oid": "<blob sha1>"}    a file read from the pinned main snapshot
          {"path": "proofs/<id>.lean", "sha256": "<hex>", "body_file": "<local path>"}   a file given by bytes
       (the bucket mode described in README.md feeds the second form; this build is run on merged files only)
Output one JSON verdict per file, on stdout as `LTSV <json>` and in --out (JSON Lines):
          sha256, path, ok, verdict, reason, lean_ms, wall_ms, toolchain, mathlib_rev, fc_commit, main_commit, ...
       and a summary line `LTSSUM <json>`.

Never stops on a bad proof: every per-file failure becomes a verdict (fault/rejected), and the batch goes on.
"""
import argparse, concurrent.futures as cf, gzip, hashlib, json, os, random, re, shutil, signal, subprocess as sp
import stat, sys, threading, time
from pathlib import Path

T_START = time.time()
LOCK = threading.Lock()
PRINT_LOCK = threading.Lock()


def now():
    return round(time.time() - T_START, 3)


def say(kind, **row):
    with PRINT_LOCK:
        print("LTSEV " + json.dumps(dict(event=kind, t=now(), **row), separators=(",", ":"), sort_keys=True), flush=True)


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def git_oid(b):
    return hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest()


def run(cmd, **kw):
    kw.setdefault("check", True)
    return sp.run(cmd, **kw)


# ---------------------------------------------------------------------------------------------------------------------
# 1. Warm Lean tree: restore the chunked tar from the read-only bucket mount (same format as lean-check-runner's
#    balanced-v1/balanced.py: index.json rows [n, raw size, gz size, sha256 of the .gz]; tar of /w/elan and /w/fc).
# ---------------------------------------------------------------------------------------------------------------------
def restore_cache(store, prefix, index_sha256, dest):
    d = Path(store) / prefix
    raw = (d / "index.json").read_bytes()
    if sha256_bytes(raw) != index_sha256:
        raise SystemExit("cache index.json does not match the pinned sha256")
    rows = json.loads(raw)
    assert [r[0] for r in rows] == list(range(len(rows)))
    need = sum(r[1] for r in rows)
    if shutil.disk_usage(dest).free < need + (4 << 30):
        raise SystemExit("not enough disk for the cache (%d bytes needed)" % need)

    def unpack(row):
        n, size, zsize, h = row
        for attempt in range(4):
            try:
                b = (d / ("%04d.gz" % n)).read_bytes()
                if len(b) == zsize and sha256_bytes(b) == h:
                    a = gzip.decompress(b)
                    if len(a) == size:
                        return a
            except OSError:
                pass
            time.sleep(2 ** attempt)
        raise SystemExit("cache chunk %d missing or corrupt" % n)

    t0 = time.time()
    with cf.ThreadPoolExecutor(4) as pool, sp.Popen(["tar", "-C", str(dest), "--no-same-owner", "-xf", "-"],
                                                     stdin=sp.PIPE) as tar:
        ahead = 6
        futs = {i: pool.submit(unpack, rows[i]) for i in range(min(ahead, len(rows)))}
        for i in range(len(rows)):
            tar.stdin.write(futs.pop(i).result())
            if i + ahead < len(rows):
                futs[i + ahead] = pool.submit(unpack, rows[i + ahead])
        tar.stdin.close()
        if tar.wait() != 0:
            raise SystemExit("tar failed while restoring the cache")
    return dict(parts=len(rows), bytes=need, seconds=round(time.time() - t0, 1))


# ---------------------------------------------------------------------------------------------------------------------
# 2. Main snapshot at one pinned commit: the trusted checker (tools/, data/), the merged libraries (reductions/,
#    statements/), the proposals (content/proposals/) and the requested proof files. Read-only from here on.
# ---------------------------------------------------------------------------------------------------------------------
def select_merged(dest, commit, n, seed):
    """make_inputs.py, in the job: the same seeded choice among main's proofs/*.lean (tree listing only)."""
    out = run(["git", "-C", str(dest), "ls-tree", "-z", commit, "proofs/"], capture_output=True).stdout
    rows = []
    for entry in out.split(b"\0"):
        if not entry:
            continue
        meta, path = entry.split(b"\t", 1)
        mode, kind, oid = meta.split()
        if kind == b"blob" and path.endswith(b".lean"):
            rows.append((path.decode(), oid.decode()))
    rows.sort()
    random.Random(seed).shuffle(rows)
    return [{"path": p, "git_oid": o} for p, o in rows[:n]]


def fetch_main(url, commit, dest, proof_paths, select=None):
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
    t0 = time.time()
    run(["git", "init", "-q", str(dest)], env=env)
    g = ["git", "-C", str(dest)]
    run(g + ["remote", "add", "origin", url], env=env)
    # a partial clone, as `git clone --filter=blob:none` sets it up: blobs come with the checkout, in one batch
    for k, v in (("core.repositoryformatversion", "1"), ("extensions.partialClone", "origin"),
                 ("remote.origin.promisor", "true"), ("remote.origin.partialclonefilter", "blob:none")):
        run(g + ["config", k, v], env=env)
    run(g + ["config", "core.sparseCheckout", "true"], env=env)
    run(g + ["config", "core.sparseCheckoutCone", "false"], env=env)
    for attempt in range(4):
        r = sp.run(g + ["fetch", "-q", "--depth", "1", "--filter=blob:none", "origin", commit], env=env)
        if r.returncode == 0:
            break
        time.sleep(15 * (attempt + 1))
    else:
        raise SystemExit("could not fetch main at %s" % commit)
    t_fetch = time.time() - t0
    chosen = None
    if select:
        chosen = select(dest)
        proof_paths = list(proof_paths) + [it["path"] for it in chosen]
    patterns = ["/tools/", "/data/", "/reductions/", "/statements/", "/content/proposals/"] + ["/" + p for p in proof_paths]
    (dest / ".git/info").mkdir(parents=True, exist_ok=True)
    (dest / ".git/info/sparse-checkout").write_text("\n".join(patterns) + "\n")
    for attempt in range(4):
        r = sp.run(g + ["checkout", "-q", commit], env=env)
        if r.returncode == 0:
            break
        time.sleep(15 * (attempt + 1))
    else:
        raise SystemExit("could not check out main at %s" % commit)
    head = run(g + ["rev-parse", "HEAD"], capture_output=True, text=True, env=env).stdout.strip()
    if head != commit:
        raise SystemExit("main snapshot is at %s, expected %s" % (head, commit))
    return dict(seconds=round(time.time() - t0, 1), tree_fetch_s=round(t_fetch, 1)), chosen


# ---------------------------------------------------------------------------------------------------------------------
# 3. Per file, as tools/batch_check.sh prepare() + lint_in_sandbox() + sandbox() + needs_solo_retry().
# ---------------------------------------------------------------------------------------------------------------------
PATH_RE = re.compile(r"^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$")  # batch_check.sh prepare()


class Ctx:
    pass


def usable_cpus():
    """CPUs this container may use: the cgroup v2 quota (cpu.max), else the affinity mask. HF Jobs containers show
    the host's 64 CPUs with a quota of 8 (cpu-upgrade); os.cpu_count() and the affinity mask both say 64."""
    n = len(os.sched_getaffinity(0))
    try:
        quota, period = Path("/sys/fs/cgroup/cpu.max").read_text().split()
        if quota != "max":
            n = min(n, max(1, int(int(quota) / int(period))))
    except (OSError, ValueError):
        pass
    return n


def anon_rss_kib(pids):
    total = 0
    for pid in pids:
        try:
            with open("/proc/%d/status" % pid) as f:
                for line in f:
                    if line.startswith("RssAnon:"):
                        total += int(line.split()[1])
                        break
        except OSError:
            pass
    return total


def session_pids(sid, with_comm=False):
    out = []
    for name in os.listdir("/proc"):
        if not name.isdigit():
            continue
        try:
            with open("/proc/%s/stat" % name) as f:
                st = f.read()
            fields = st[st.rindex(")") + 2:].split()
            if int(fields[3]) == sid:  # field 6 (session) after pid, comm, state, ppid, pgrp
                out.append((int(name), st[st.index("(") + 1:st.rindex(")")]) if with_comm else int(name))
        except (OSError, ValueError, IndexError):
            pass
    return out


def cgroup_pressure():
    """(anonymous bytes of the job's cgroup, its memory.max): page cache (the restored tree, mapped .olean files) is
    reclaimable and is not counted."""
    try:
        anon = None
        for line in Path("/sys/fs/cgroup/memory.stat").read_text().split("\n"):
            if line.startswith("anon "):
                anon = int(line.split()[1])
        mx = Path("/sys/fs/cgroup/memory.max").read_text().strip()
        return anon, (int(mx) if mx != "max" else None)
    except (OSError, ValueError):
        return None, None


RUNNING = {}  # pid -> dict(anon=kib)

# ---------------------------------------------------------------------------------------------------------------------
# Sandbox (v4): lts_sandbox.py, copied at start into a root-owned directory so the mount cannot change it mid-job.
# ---------------------------------------------------------------------------------------------------------------------
SANDBOX_SRC = Path(__file__).resolve().with_name("lts_sandbox.py")
SANDBOX = {"on": False, "path": None, "abi": None}
UID_LOCK = threading.Lock()
UID_RANGE = [50000, 65000]  # narrowed at start to what /proc/self/uid_map and gid_map both map
UID_NEXT = [UID_RANGE[0]]


def id_range():
    """The container runs in a user namespace that maps only some ids (chown to 200001 gives EINVAL): use
    [50000, 65000) if both maps cover it, else the top 10000 ids of the mapping that holds uid 0."""
    lo, hi = UID_RANGE
    for f in ("/proc/self/uid_map", "/proc/self/gid_map"):
        rows = [[int(x) for x in l.split()] for l in Path(f).read_text().splitlines() if l.strip()]
        if not any(r[0] <= lo and hi <= r[0] + r[2] for r in rows):
            r = next(r for r in rows if r[0] <= 0 < r[0] + r[2])
            top = r[0] + r[2] - 2  # keep 65534 (nobody) and the last id out
            lo, hi = max(1000, top - 10000), top
    if hi - lo < 1000:
        raise SystemExit("sandbox: the user namespace maps too few ids for per-check uids")
    UID_RANGE[:] = [lo, hi]
    UID_NEXT[0] = lo
    return lo, hi


def next_uid():
    """A uid used by no one else in the container, fresh for every sandboxed phase (wraps inside the mapped range;
    a uid is only reused after every process of it was killed)."""
    with UID_LOCK:
        UID_NEXT[0] += 1
        if UID_NEXT[0] >= UID_RANGE[1]:
            UID_NEXT[0] = UID_RANGE[0] + 1
        return UID_NEXT[0]


def own(uid, *dirs):
    """Hand directories the harness created (as root) to the check's uid; never follows symlinks."""
    for d in dirs:
        os.lchown(d, uid, uid)
        if os.path.islink(d):
            raise SystemExit("refusing to hand a symlink to a check: %s" % d)
        os.chmod(d, 0o700)


def sandboxed(ctx, uid, rw, ro, cmd):
    """The argv that runs cmd confined (or cmd itself with --no-sandbox, trusted input only)."""
    if not SANDBOX["on"]:
        return cmd
    argv = [sys.executable, "-I", SANDBOX["path"], "--uid", str(uid)]
    for d in rw:
        argv += ["--rw", str(d)]
    for d in ro:
        argv += ["--ro", str(d)]
    return argv + ["--"] + cmd


def uid_pids(uid):
    """Live processes of uid. Zombies are dead: the ones the harness inherited (this job's python is PID 1, so a
    check's orphans are reparented to it) are reaped here, except a check's own direct child, which guarded() reaps."""
    out = []
    me = os.getpid()
    for name in os.listdir("/proc"):
        if not name.isdigit():
            continue
        try:
            with open("/proc/%s/status" % name) as f:
                st = dict(l.split(":", 1) for l in f.read().splitlines() if ":" in l)
            if uid not in [int(x) for x in st["Uid"].split()]:
                continue
            pid = int(name)
            if st["State"].strip().startswith("Z"):
                if int(st["PPid"]) == me and pid not in RUNNING:
                    try:
                        os.waitpid(pid, os.WNOHANG)
                    except ChildProcessError:
                        pass
                continue
            out.append(pid)
        except (OSError, ValueError, KeyError):
            pass
    return out


def kill_uid(uid):
    """SIGKILL every process running as the check's uid (setsid/double-fork cannot escape this), until none is left."""
    if uid is None:
        return 0
    killed = 0
    for _ in range(200):
        pids = uid_pids(uid)
        if not pids:
            return killed
        for pid in pids:
            try:
                os.kill(pid, signal.SIGKILL)
                killed += 1
            except (ProcessLookupError, PermissionError):
                pass
        time.sleep(0.05)
    return killed


def safe_read(path, limit=4 << 20):
    """Read a file the sandbox could have written: a regular file, not a symlink, one link, bounded; else None."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
    except OSError:
        return None
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode) or st.st_nlink != 1 or st.st_size > limit:
            return None
        return os.read(fd, limit + 1)[:limit]
    finally:
        os.close(fd)


def safe_json(path):
    b = safe_read(path)
    if b is None:
        return None
    try:
        return json.loads(b.decode("utf-8"))
    except (UnicodeDecodeError, ValueError):
        return None


def sandbox_start(ctx, W):
    """Copy the helper next to the job's work dir, check the kernel offers it, and run one trivial confined command.
    Any failure stops the job: nothing is checked unconfined by accident."""
    d = W / "sbx"
    d.mkdir(mode=0o755, exist_ok=True)
    dst = d / "lts_sandbox.py"
    shutil.copyfile(SANDBOX_SRC, dst)
    os.chmod(dst, 0o644)
    SANDBOX["path"] = str(dst)
    SANDBOX["sha256"] = sha256_bytes(dst.read_bytes())
    pr = json.loads(sp.run([sys.executable, "-I", str(dst), "--probe"], capture_output=True, text=True, check=True).stdout)
    SANDBOX["abi"] = pr["landlock_abi"]
    if SANDBOX["abi"] < 4:
        raise SystemExit("sandbox: Landlock ABI %s on this kernel; refusing to check (use --no-sandbox only for merged files)" % SANDBOX["abi"])
    SANDBOX["on"] = True
    SANDBOX["uids"] = id_range()
    uid = next_uid()
    t = W / "sbx-test"
    t.mkdir(exist_ok=True)
    own(uid, t)
    r = sp.run(sandboxed(ctx, uid, [t], [], ["sh", "-c", "id -u; echo ok > \"$1\"/f; cat /proc/self/status", "sh", str(t)]),
               capture_output=True, text=True, env={"PATH": "/usr/bin:/bin"})
    st = dict(l.split(":", 1) for l in r.stdout.splitlines() if ":" in l)
    good = (r.returncode == 0 and r.stdout.split("\n")[0] == str(uid) and (t / "f").read_text() == "ok\n"
            and st.get("NoNewPrivs", "").strip() == "1" and st.get("Seccomp", "").strip() == "2"
            and st.get("CapEff", "").strip() == "0" * 16)
    kill_uid(uid)
    shutil.rmtree(t, ignore_errors=True)
    if not good:
        raise SystemExit("sandbox: self-check failed (rc %s): %s" % (r.returncode, (r.stdout + r.stderr)[-600:]))
    return dict(landlock_abi=SANDBOX["abi"], helper_sha256=SANDBOX["sha256"], uids=SANDBOX["uids"],
                uid_map=Path("/proc/self/uid_map").read_text().split())


def kill_session(sid):
    """SIGKILL every process of the check's session (GNU timeout moves itself to a process group of its own)."""
    for pid in [sid] + session_pids(sid):
        for kill in (os.killpg, os.kill):
            try:
                kill(pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass


def guarded(cmd, cwd, env, log_path, cap_kib, wall_timeout, uid=None):
    """Run cmd in its own session. Kill the whole session (SIGKILL, exit 137) when its anonymous memory passes cap_kib
    (the systemd-run MemoryMax=... OOMPolicy=kill of production), or when the job's cgroup is about to run out (the
    largest check goes; it is then a resource fault and is checked again alone). Returns (rc, rusage, reason)."""
    with open(log_path, "wb") as log:
        p = sp.Popen(cmd, cwd=cwd, env=env, stdin=sp.DEVNULL, stdout=log, stderr=sp.STDOUT, start_new_session=True)
    killed = {"why": None}
    peak = {"anon_mb": 0, "procs": 0, "lean_procs": 0}
    stop = threading.Event()
    with LOCK:
        RUNNING[p.pid] = dict(anon=0, killed=killed, uid=uid)

    def watch():
        while not stop.wait(1.0):
            procs = session_pids(p.pid, with_comm=True)
            pids = [q for q, _ in procs]
            if uid is not None:  # a process that left the session (setsid) still counts: found by uid
                extra = set(uid_pids(uid)) - set(pids)
                pids += sorted(extra)
                procs += [(q, "?") for q in sorted(extra)]
            anon = anon_rss_kib(pids)
            peak["anon_mb"] = max(peak["anon_mb"], anon // 1024)
            peak["procs"] = max(peak["procs"], len(procs))
            peak["lean_procs"] = max(peak["lean_procs"], sum(1 for _, c in procs if c == "lean"))
            with LOCK:
                RUNNING[p.pid]["anon"] = anon
            if cap_kib and anon > cap_kib:
                killed["why"] = "cap"
                kill_session(p.pid)
                kill_uid(uid)
                return

    w = threading.Thread(target=watch, daemon=True)
    w.start()
    deadline = time.time() + wall_timeout + 60
    rc, ru = None, None
    while True:
        try:
            pid, status, ru = os.wait4(p.pid, os.WNOHANG)
        except ChildProcessError:
            break
        if pid:
            rc = os.waitstatus_to_exitcode(status)
            break
        if time.time() > deadline:
            killed["why"] = killed["why"] or "deadline"
            kill_session(p.pid)
        time.sleep(0.2)
    stop.set()
    kill_session(p.pid)  # nothing of this check may outlive it
    peak["leftover_killed"] = kill_uid(uid)
    with LOCK:
        RUNNING.pop(p.pid, None)
    if rc is not None and rc < 0:
        rc = 128 - rc
    return rc, ru, killed["why"], peak


def global_guard(ctx):
    """When the job's cgroup is close to its limit, kill the check using the most anonymous memory."""
    while not ctx.done.is_set():
        time.sleep(2)
        cur, mx = cgroup_pressure()
        if not cur or not mx or cur < 0.93 * mx:
            continue
        with LOCK:
            if not RUNNING:
                continue
            pid, info = max(RUNNING.items(), key=lambda kv: kv[1]["anon"])
            info["killed"]["why"] = "job-memory"
        say("memory_pressure", current=cur, max=mx, killed_pid=pid)
        kill_session(pid)
        kill_uid(info.get("uid"))


def clean_env(ctx, home, fc, extra=()):
    # bubblewrap --clearenv + the --setenv list of tools/batch_check.sh sandbox()
    env = {"PATH": "%s/bin:/usr/local/bin:/usr/bin:/bin" % ctx.elan, "HOME": str(home), "LANG": "C.UTF-8", "ELAN_HOME": ctx.elan,
           "OMA_FC": str(fc), "TMPDIR": str(home)}
    env.update(dict(extra))
    return env


def link_tree(src, dst, names):
    for name in names:
        s = src / name
        if s.exists():
            (dst / name).symlink_to(s)


def stage_root(ctx, W, rel, body, full):
    """W/root as production builds it: tools/ and data/ of main; for lint only the prerequisites
    (tools/proof_checkout.py --prerequisites); for a file importing a merged module, all of reductions/ and statements/."""
    root = W / "root"
    if root.exists():
        shutil.rmtree(root)
    root.mkdir(parents=True)
    link_tree(ctx.main, root, ["tools", "data"])
    if full:
        link_tree(ctx.main, root, ["reductions", "statements"])
    else:
        paths = sp.run(["python3", "-I", str(ctx.main / "tools/proof_checkout.py"), "--prerequisites", rel],
                       capture_output=True, text=True, check=True).stdout.split("\n")
        for p in paths:
            if not p or p.startswith("content/proposals/"):
                continue
            s = ctx.main / p
            if s.exists() or s.is_symlink():
                (root / p).parent.mkdir(parents=True, exist_ok=True)
                os.link(s, root / p)
    # stage_proposal(): content/proposals/<id>.json for the file's problem id, when main has it
    pid = rel.split("/", 1)[1].split(".", 1)[0]
    if re.fullmatch(r"[a-z0-9][a-z0-9-]{4,70}", pid):
        s = ctx.main / "content/proposals" / (pid + ".json")
        if s.is_file():
            (root / "content/proposals").mkdir(parents=True, exist_ok=True)
            shutil.copyfile(s, root / "content/proposals" / (pid + ".json"))
    (root / rel).parent.mkdir(parents=True, exist_ok=True)
    (root / rel).write_bytes(body)
    return root


def fc_workspace(ctx, W):
    """A fresh writable formal-conjectures project per check, as production's --bind $FW $OMA_FC with
    OMA_FC_TEMPLATE and OMA_FC_SHARED_SOURCES=1: the source directories of the template are shared (symlinks here, read-only
    binds there), Mathlib's packages are shared, and tools/check.sh itself copies the root files and .lake/build."""
    fw = W / "fc"
    if fw.exists():
        shutil.rmtree(fw)
    (fw / ".lake").mkdir(parents=True)
    (fw / ".lake/packages").symlink_to(ctx.fc / ".lake/packages")
    for s in ctx.fc.iterdir():
        if s.is_dir() and not s.is_symlink() and s.name not in (".lake", ".git", "OMAReductions", "OMAStatements"):
            (fw / s.name).symlink_to(s)
    (fw / ".git").write_text("gitdir: %s\n" % (ctx.fc / ".git"))
    return fw


TIMES_RE = re.compile(r"^(lint|lintread|prepare|stage|build|lean|audit|total)=([0-9]{1,7}\.[0-9]{2})$")


def check_times(log_path):
    try:
        tail = Path(log_path).read_bytes()[-65536:].decode("utf-8", "replace")
    except OSError:
        return {}
    lines = [l for l in tail.split("\n") if l.startswith("check times: ")]
    got = {}
    if lines:
        for kv in lines[-1][:256].split()[2:]:
            m = TIMES_RE.match(kv)
            if m and m.group(1) not in got:
                got[m.group(1)] = float(m.group(2))
    return got


def needs_solo_retry(v, overlapped):  # tools/batch_check.sh needs_solo_retry(), same reasons
    r = v.get("reason") or ""
    resource = r.startswith(("timeout:", "checker produced no verdict: out of memory", "checker infrastructure:")) or (
        r.startswith("does not compile (exit ") and r.endswith(": killed)"))
    ambiguous = r.startswith(("does not compile", "compiler reported errors", "checker produced no verdict", "could not build"))
    return v.get("verdict") in ("rejected", "fault") and (resource or (overlapped and ambiguous))


def lint_phase(ctx, W, rel, body):
    root = stage_root(ctx, W, rel, body, full=False)
    out = W / "out"
    if out.exists():
        shutil.rmtree(out)
    out.mkdir()
    home = W / "home"
    if home.exists():
        shutil.rmtree(home)
    home.mkdir()
    uid = next_uid()
    own(uid, out, home)
    # (/usr/local/bin: the python:3.12 image's python3; production's sandbox has Ubuntu's /usr/bin/python3)
    env = {"PATH": "/usr/local/bin:/usr/bin:/bin", "HOME": str(home), "LANG": "C.UTF-8", "TMPDIR": str(home)}
    t0 = time.time()
    # lint_in_sandbox(): ulimit -v 524288, timeout -k 5 30, check.sh --batch-lint-only; root read-only, out writable
    # (v4: + the main snapshot read-only, because tools/ and data/ are symlinks into it)
    cmd = sandboxed(ctx, uid, [out, home], [root, ctx.main], ["bash", "-c",
          'ulimit -v 524288 && exec timeout -k 5 30 bash tools/check.sh "$1" "$2" --batch-lint-only', "lint", rel,
          str(out / "lint.json")])
    try:
        r = sp.run(cmd, cwd=root, env=env, stdin=sp.DEVNULL, capture_output=True, timeout=120)
    except sp.TimeoutExpired:
        r = sp.CompletedProcess(cmd, 124, b"", b"lint sandbox: harness timeout")
    finally:
        kill_uid(uid)
    lint_s = round(time.time() - t0, 2)
    lint = safe_json(out / "lint.json")
    if not isinstance(lint, dict):
        lint = None
    if r.returncode == 0 and lint and lint.get("ok") is True and lint.get("file") == rel and isinstance(lint.get("imports"), str):
        return "ok", lint, lint_s
    if r.returncode == 1 and lint and lint.get("ok") is False and lint.get("file") == rel and \
            lint.get("verdict") == "rejected" and str(lint.get("reason", "")).startswith("lint: "):
        return "rejected", lint, lint_s
    return "error", {"rc": r.returncode, "stderr": r.stderr[-400:].decode("utf-8", "replace")}, lint_s


def sandbox_phase(ctx, W, rel, body, lint, cap_kib, compare=True):
    module = lint.get("imports")
    full = not (module == "Mathlib" or module.startswith("FormalConjectures."))
    root = stage_root(ctx, W, rel, body, full=full)
    fw = fc_workspace(ctx, W)
    out = W / "out"
    home = W / "home"
    for d in (out, home):  # fresh: nothing the lint phase's process left there is trusted
        if d.exists():
            shutil.rmtree(d)
        d.mkdir()
    uid = next_uid()
    own(uid, out, home, fw, fw / ".lake")
    # git refuses a repository whose .git another uid owns (safe.directory); the template's .git is root's, read-only
    (home / ".gitconfig").write_text("[safe]\n\tdirectory = *\n")
    env_extra = [("OMA_FC_TEMPLATE", str(ctx.template)), ("OMA_FC_SHARED_SOURCES", "1")]
    if WITNESS["on"]:  # H2: check.sh writes the submission's .olean here (inert until check.sh has the H2 line)
        env_extra.append(("OMA_OLEAN_OUT", str(out / "sub.olean")))
    env = clean_env(ctx, home, fw, env_extra)
    # Production passes --batch-lint-result (check.sh reads /work/lint.json inside the sandbox). Without a mount
    # namespace that fixed path cannot be private to a check, so check.sh runs its own lint (same tools/lint.py, same
    # file) and the two lint results are compared below: any difference is reported, never silently accepted.
    # sandbox(): writable fc workspace, out and home; read-only root, main snapshot, template (+ Mathlib packages), elan
    # (witness mode: + the read-only deps project, the template; H3)
    ro = [root, ctx.main, ctx.fc, ctx.elan] + ([ctx.template] if ctx.template != ctx.fc else [])
    cmd = sandboxed(ctx, uid, [out, home, fw], ro,
                    ["timeout", "-k", "30", str(ctx.timeout), "bash", "tools/check.sh", rel, str(out / "verdict.json")])
    t0 = time.time()
    rc, ru, killed, peak = guarded(cmd, root, env, W / "sandbox.log", cap_kib, ctx.timeout, uid=uid)
    wall = time.time() - t0
    v = safe_json(out / "verdict.json")
    if not isinstance(v, dict):
        v = None
    if v is None:
        if rc == 137 and killed in ("cap", "job-memory"):
            v = {"verdict": "fault", "reason": "checker produced no verdict: out of memory (over %s)" % ctx.mem_label(cap_kib)}
        else:
            v = {"verdict": "fault", "reason": "checker produced no verdict (exit %s)" % rc}
    shutil.rmtree(fw, ignore_errors=True)
    extra = dict(rc=rc, wall_s=round(wall, 2), killed=killed, staged_full=full, peak=peak,
                 cpu_s=round(ru.ru_utime + ru.ru_stime, 2) if ru else None,
                 maxrss_mb=round(ru.ru_maxrss / 1024) if ru else None, times=check_times(W / "sandbox.log"))
    # the lint fields check.sh used (it merges them into its verdict) must equal the lint phase's
    keys = ("file", "type", "problem", "imports", "theorem", "target", "skipAxiomsOf", "hypotheses")
    if compare and v.get("verdict") in ("accepted", "rejected") and "file" in v:
        diff = [k for k in keys if v.get(k) != lint.get(k)]
        if diff:
            extra["lint_mismatch"] = diff
    return v, extra


def check_one(ctx, item, lane, alone=False, hook=None):
    """hook(rec, W), witness mode: called once the verdict is known, before the lane directory is removed; an
    exception from it (WitnessDown) stops the job, it never becomes a verdict."""
    rel = item["path"]
    W = ctx.work / ("w%d" % lane)
    if W.exists():
        shutil.rmtree(W)
    W.mkdir(parents=True)
    os.chmod(W, 0o711)
    rec = dict(path=rel, toolchain=ctx.toolchain, mathlib_rev=ctx.mathlib_rev, fc_commit=ctx.fc_commit,
               main_commit=ctx.main_commit, checker=ctx.checker_digest, alone=alone, sandbox=SANDBOX["on"])
    t0 = time.time()
    try:
        if "body_file" in item:
            body = Path(item["body_file"]).read_bytes()
        else:
            body = (ctx.main / rel).read_bytes()
        rec["sha256"] = sha256_bytes(body)
        rec["git_oid"] = git_oid(body)
        if item.get("sha256") and item["sha256"] != rec["sha256"]:
            return dict(rec, ok=False, verdict="fault", reason="input bytes do not match the given sha256")
        if item.get("git_oid") and item["git_oid"] != rec["git_oid"]:
            return dict(rec, ok=False, verdict="fault", reason="input bytes do not match the given git blob id")
        if not PATH_RE.match(rel):  # batch_check.sh prepare(): same path rule and text
            return dict(rec, ok=False, verdict="rejected", reason="the one change must be a new file proofs/<id>.lean, reductions/<id>.R<n>.lean or statements/<id>.lean (letters, digits, _ . - only), or a shorter version of a proofs/<id>.lean already on main")
        state, lint, lint_s = lint_phase(ctx, W, rel, body)
        rec["lint_s"] = lint_s
        if WITNESS["on"] and state != "error":
            keep_lint(W)  # H4: the witness reads the lint phase's own lint.json
        if state == "rejected":
            v, extra = lint, {}
        elif state == "error":
            # production: a lint sandbox that fails falls back to check.sh's own lint on the full tree
            v, extra = sandbox_phase(ctx, W, rel, body, {"imports": "OMAReductions.fallback"}, ctx.cap_kib(alone),
                                     compare=False)
            extra["lint_error"] = lint
        else:
            v, extra = sandbox_phase(ctx, W, rel, body, lint, ctx.cap_kib(alone))
        rec.update(extra)
        rec["verdict"] = v.get("verdict")
        rec["reason"] = v.get("reason")
        rec["ok"] = v.get("verdict") == "accepted" and "lint_mismatch" not in extra
        for k in ("problem", "type", "theorem", "polarity", "kind"):
            if k in v:
                rec[k] = v[k]
        if not rec["ok"]:
            rec["log_tail"] = str(v.get("log", ""))[-1500:]
            try:
                rec["sandbox_head"] = (W / "sandbox.log").read_bytes()[:3000].decode("utf-8", "replace")
                rec["sandbox_tail"] = (W / "sandbox.log").read_bytes()[-1500:].decode("utf-8", "replace")
            except OSError:
                pass
        t = rec.get("times", {})
        rec["lean_ms"] = int(round(1000 * (t.get("lean", 0.0) + t.get("build", 0.0) + t.get("stage", 0.0)))) if t else None
    except Exception as e:  # a bad file or a checker hiccup never stops the batch
        rec.update(ok=False, verdict="fault", reason="harness error: %s: %s" % (type(e).__name__, str(e)[:300]))
    finally:
        rec["wall_ms"] = int(round(1000 * (time.time() - t0)))
        try:
            if hook is not None:
                hook(rec, W)
        finally:
            shutil.rmtree(W, ignore_errors=True)
    return rec


def controls(ctx, items):
    """Two synthetic negative controls built in the job from merged files (never from a pull request): a truncated
    proof (must not compile) and a proof with an extra `sorry` lemma (lint must refuse it). Both must be rejected."""
    out = []
    picks = [it for it in items if it["path"].startswith("proofs/")][:2]
    cdir = ctx.work / "controls"
    cdir.mkdir(parents=True, exist_ok=True)
    for i, it in enumerate(picks):
        body = (ctx.main / it["path"]).read_bytes()
        if i == 0:
            lines = body.split(b"\n")
            bad = b"\n".join(lines[: max(3, int(len(lines) * 0.6))]) + b"\n"
            kind = "truncated"
        else:
            bad = body + b"\ntheorem lts_control_extra : (1 : Nat) = 2 := by sorry\n"
            kind = "sorry"
        f = cdir / ("%d.lean" % i)
        f.write_bytes(bad)
        out.append({"path": it["path"], "sha256": sha256_bytes(bad), "body_file": str(f), "control": kind})
    return out


# ---------------------------------------------------------------------------------------------------------------------
# Witness mode (tools/hf/DESIGN.md H1, H3-H6). Off unless --witness is given; without it this file behaves as v4.
# The witness (tools/hf/hf_witness.py) is a separate root process that holds the key; this harness only hands it the
# key once (H1), prebuilds the merged modules (H3), runs the two pinned controls (H5) and one observation per case
# (H4), and gives it a replay config whose search path is root-owned and read-only (H6).
# ---------------------------------------------------------------------------------------------------------------------
POSITIVE = "proofs/Erdos501.erdos_501.variants.gladysz_size2.lean"  # tools/hf_gate.py and hf_witness.py CONTROL
CONTROL = [POSITIVE, "neg/wrong/" + POSITIVE]
# H5: the negative control. It passes lint and compiles to an .olean with no error (so check.sh's `lean -o` writes
# one), but it proves the statement with the upstream declaration itself, which formal-conjectures leaves as `sorry`
# (FormalConjectures/ErdosProblems/501.lean at 9097e2f). check.sh's axiom audit rejects it (sorryAx), and the
# witness's own replay of its olean must too (axioms outside the allowed three). A file that does not compile would
# show nothing about the replay. Staged at the positive control's path, as hf_witness.py control() expects.
NEGATIVE_BODY = ("import FormalConjectures.ErdosProblems.\u00ab501\u00bb\n"
                 "\n"
                 "open Erdos501 in\n"
                 "theorem OMA.solution : type_of% @Erdos501.erdos_501.variants.gladysz_size2 :=\n"
                 "  erdos_501.variants.gladysz_size2\n").encode()
WITNESS = {"on": False, "client": None, "dead": None, "deps": None, "cases": {}, "lock": threading.Lock()}
MODULE_RE = re.compile(r"(FormalConjectures|OMAStatements|OMAReductions)(\.[\w\u00ab\u00bb']+)+")


class WitnessDown(RuntimeError):
    """The witness refused or exited: the job signs nothing and publishes nothing."""


def take_witness_key(environ, enabled):
    """H1: remove LTS_WITNESS_KEY from this process's environment before anything else runs, so that no child ever
    inherits it. Returns the key with --witness; refuses a key without --witness and --witness without a key."""
    key = environ.pop("LTS_WITNESS_KEY", None)
    if enabled and not key:
        raise SystemExit("--witness needs the LTS_WITNESS_KEY job secret")
    if key and not enabled:
        raise SystemExit("LTS_WITNESS_KEY is set but --witness is not given: refusing to run")
    return key


def control_pins(positive, negative):
    """H5: `context.controls` as the campaign pins it: {name: [git blob id, sha256]} of both control files."""
    return {CONTROL[0]: [git_oid(positive), sha256_bytes(positive)],
            CONTROL[1]: [git_oid(negative), sha256_bytes(negative)]}


def check_control_pins(context, positive, negative):
    """The campaign's context must pin exactly these two files; else stop before any check (the witness would)."""
    pins = context.get("controls") if isinstance(context, dict) else None
    if pins != control_pins(positive, negative):
        raise SystemExit("the campaign context does not pin these control files (context.controls)")


def witness_items(cases, items):
    """Each input is one campaign case: {"pr", "path", "body_file"} whose path and bytes are the case's files[0]. The
    pinned blob id and sha256 are copied into the item, so check_one() refuses other bytes before any check."""
    out, seen = [], set()
    for it in items:
        pr = str(it.get("pr", ""))
        case = cases.get(pr)
        if case is None or pr in seen:
            raise SystemExit("input %r is not a campaign case, or is listed twice" % pr)
        path, oid, digest = case["files"][0]
        if it.get("path") != path or it.get("sha256", digest) != digest or it.get("git_oid", oid) != oid:
            raise SystemExit("input for case %s does not match the campaign's files[0]" % pr)
        seen.add(pr)
        out.append(dict(it, pr=pr, sha256=digest, git_oid=oid))
    return out


def merged_module(path):
    """statements/<n>.lean -> (OMAStatements, S_<m>), reductions/<n>.lean -> (OMAReductions, R_<m>): the module that
    tools/oma_stage.lean (and check.sh copy_library) stages a merged file as; <m> is <n> with every character that is
    not an ASCII letter or digit replaced by _ (Lean's Char.isAlphanum)."""
    m = re.fullmatch(r"(statements|reductions)/([^/]+)\.lean", path)
    if not m:
        return None
    lib, prefix = {"statements": ("OMAStatements", "S_"), "reductions": ("OMAReductions", "R_")}[m.group(1)]
    return lib, prefix + re.sub(r"[^A-Za-z0-9]", "_", m.group(2))


def case_deps(files, deps_root):
    """H4: the `deps` of one observation: for each files[1:] entry, in order, the source and .olean prebuilt in the
    deps project (H3). Returns (deps, None), or (None, why) when one is missing or is not the pinned bytes: the case is
    then not observed and the witness lists it as missing (review), instead of stopping the whole job."""
    out = []
    for path, oid, digest in files[1:]:
        mod = merged_module(path)
        if mod is None:
            return None, "not a merged module: %s" % path
        lib, name = mod
        src = Path(deps_root) / lib / (name + ".lean")
        olean = Path(deps_root) / ".lake/build/lib/lean" / lib / (name + ".olean")
        for p in (src, olean):
            if p.is_symlink() or not p.is_file():
                return None, "not prebuilt: %s" % p
        b = src.read_bytes()
        if git_oid(b) != oid or sha256_bytes(b) != digest:
            return None, "prebuilt source differs from the pinned file: %s" % path
        out.append({"source": str(src), "olean": str(olean)})
    return out, None


def observation(W, rel, deps):
    """H4: what the witness reads for one check of lane W: the staged body, lint.json (kept from the lint phase),
    check.sh's verdict.json and the .olean check.sh wrote (OMA_OLEAN_OUT, H2), and the prebuilt deps."""
    obs = {"body": str(W / "root" / rel), "lint": str(W / "obs" / "lint.json"),
           "verdict": str(W / "out" / "verdict.json"), "olean": str(W / "out" / "sub.olean")}
    if deps:
        obs["deps"] = deps
    return obs


def keep_lint(W):
    """Move the lint phase's lint.json (a regular file with one link, nothing else) into the root-owned W/obs before
    the check phase recreates out/. The witness reads and hashes it itself."""
    src = W / "out" / "lint.json"
    obs = W / "obs"
    obs.mkdir(mode=0o700, exist_ok=True)
    try:
        st = os.lstat(src)
    except OSError:
        return False
    if not stat.S_ISREG(st.st_mode) or st.st_nlink != 1:
        return False
    os.rename(src, obs / "lint.json")
    return True


def configure_lakefile(text, lib):
    """tools/check.sh configure_library(): the [[lean_lib]] entry of a merged library, with the options its files were
    checked with. Same text, so the deps project and every check's project build the same modules."""
    opts = "leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }"
    globs = "globs = [\"%s.+\"]" % lib
    if "name = \"%s\"" % lib not in text:
        return text + "\n[[lean_lib]]\nname = \"%s\"\n%s\n%s\n" % (lib, globs, opts)
    if globs + "\n" + opts not in text:
        return text.replace(globs + "\n", globs + "\n" + opts + "\n", 1)
    return text


def make_read_only(top):
    """H3/H6, as root after the deps phase: every entry under `top` owned by root and writable by no one else
    (chown -R -h root:root; chmod -R a+rX,go-w, set-id bits dropped). Links are changed, never followed."""
    for d, dirs, files in os.walk(top, followlinks=False):
        for name in [None] + dirs + files:
            p = d if name is None else os.path.join(d, name)
            st = os.lstat(p)
            os.lchown(p, 0, 0)
            if stat.S_ISLNK(st.st_mode):
                continue
            mode = (stat.S_IMODE(st.st_mode) & 0o755) | 0o444
            if stat.S_ISDIR(st.st_mode) or mode & 0o111:
                mode |= 0o111
            os.chmod(p, mode)


def search_path(lean_path, libdir, allowed):
    """H6: the replay's search path (replay.json `search_path`, the witness's LEAN_PATH): the directories Lean reads
    modules from under `lake env` in the deps project (LEAN_PATH as Lake sets it: the project's own and every package's
    .lake/build/lib/lean). Real absolute paths, in order, without duplicates. Left out: a directory that does not exist
    (nothing can be read from it, its root-owned parent cannot gain it, and the witness's trusted_dir refuses it, e.g.
    `.lake/packages/Cli/.lake/build/lib/lean`), and the toolchain's lib/lean `libdir` (Lean adds it itself, last, from
    LEAN_SYSROOT; listing it too made the replay report it twice). Any entry outside `allowed` (the deps project, the
    packages, the toolchain) stops the job."""
    roots = [os.path.realpath(a) for a in allowed]
    lib = os.path.realpath(libdir)
    out = []
    for p in [x for x in lean_path.split(os.pathsep) if x]:
        if not os.path.isabs(p):
            raise SystemExit("search path entry is not absolute: %r" % p)
        r = os.path.realpath(p)
        if not any(r == a or r.startswith(a + os.sep) for a in roots):
            raise SystemExit("search path entry outside the deps project, the packages and the toolchain: %s" % r)
        if os.path.isdir(r) and r not in out and r != lib:
            out.append(r)
    if not os.path.isdir(lib):
        raise SystemExit("the toolchain has no lib/lean: %s" % lib)
    return out


def replay_config(python, roots, toolchain, timeout=900, nproc=64):
    """H6: replay.json for hf_witness.py serve: exactly {python, toolchain, search_path, timeout, nproc}. The witness
    builds the whole replay command and environment itself (`<python> -I <measured lts_sandbox.py> ... --
    <toolchain>/bin/lean --run <measured hf_replay.lean>`, LEAN_PATH = search_path, LEAN_SYSROOT = toolchain, an empty
    cwd) and refuses any other key. `python` must be the file the runtime spec measures as `python3`."""
    return {"python": os.path.realpath(python), "toolchain": os.path.realpath(toolchain),
            "search_path": list(roots), "timeout": timeout, "nproc": nproc}


def lint_modules(ctx, items):
    """The modules the checks will import (lint's `imports`), from the lint phase alone (sandboxed; no Lean, no
    check.sh compile). These are what the deps phase builds."""
    W = ctx.work / "pre"
    mods = set()
    for it in items:
        if W.exists():
            shutil.rmtree(W)
        W.mkdir(parents=True)
        os.chmod(W, 0o711)
        try:
            body = Path(it["body_file"]).read_bytes() if "body_file" in it else (ctx.main / it["path"]).read_bytes()
            if not PATH_RE.match(it["path"]):
                continue
            state, lint, _ = lint_phase(ctx, W, it["path"], body)
            m = lint.get("imports") if state == "ok" else None
            if isinstance(m, str) and MODULE_RE.fullmatch(m):
                mods.add(m)
        finally:
            shutil.rmtree(W, ignore_errors=True)
    return sorted(mods)


def deps_phase(ctx, W, modules):
    """H3: the modules the checks import (problem files, merged statements and reductions with their closure) built
    from the main snapshot in a sandbox phase of their own, before any contributor file is compiled, into W/deps; then
    W/deps is made root-owned and read-only. It is the checks' template (OMA_FC_TEMPLATE) and the replay's search
    path, so no check phase can change a module the replay reads."""
    dp = W / "deps"
    if dp.exists():
        shutil.rmtree(dp)
    (dp / ".lake").mkdir(parents=True)
    (dp / ".lake/packages").symlink_to(ctx.fc / ".lake/packages")
    for s in ctx.fc.iterdir():
        if s.is_dir() and not s.is_symlink() and s.name not in (".lake", ".git", "OMAReductions", "OMAStatements"):
            (dp / s.name).symlink_to(s)
        elif not s.is_dir():
            shutil.copy2(s, dp / s.name, follow_symlinks=False)
    # no .git here: check.sh copies the template's root files (everything but directories) into each check's project,
    # whose own .git pointer is root's, so a .git file here would make that copy fail ("could not prepare ...")
    run(["cp", "-a", str(ctx.fc / ".lake/build"), str(dp / ".lake/build")])
    lakefile = dp / "lakefile.toml"
    for d, lib in (("reductions", "OMAReductions"), ("statements", "OMAStatements")):
        if (ctx.main / d).is_dir():
            lakefile.write_text(configure_lakefile(lakefile.read_text(encoding="utf-8"), lib), encoding="utf-8")
            (dp / lib).mkdir(exist_ok=True)
    home = W / "deps-home"
    if home.exists():
        shutil.rmtree(home)
    home.mkdir()
    # as in the check phase: git (Lake reads the packages' repositories) refuses a .git another uid owns
    (home / ".gitconfig").write_text("[safe]\n\tdirectory = *\n")
    uid = next_uid()
    # the deps uid owns its project (links are changed, never followed: the shared sources stay root's) and its home
    run(["chown", "-R", "-h", "-P", "%d:%d" % (uid, uid), str(dp), str(home)])
    env = clean_env(ctx, home, dp)
    script = ('for m in "$@"; do case "$m" in OMAStatements.*|OMAReductions.*) '
              'timeout 60 lean --run "$OMA_MAIN/tools/oma_stage.lean" "$OMA_MAIN" "$m" || echo "LTSDEPS stage-failed $m";; '
              'esac; done; for m in "$@"; do o="$(timeout 1200 lake build "$m" 2>&1)"; r=$?; '
              '[ $r = 0 ] || printf "%s\n" "$o" | tail -n 40; echo "LTSDEPS $r $m"; done')
    cmd = sandboxed(ctx, uid, [dp, home], [ctx.main, ctx.fc, ctx.elan], ["bash", "-c", script, "deps"] + list(modules))
    env["OMA_MAIN"] = str(ctx.main)
    t0 = time.time()
    rc, ru, killed, peak = guarded(cmd, dp, env, W / "deps.log", ctx.cap_kib(True), ctx.timeout, uid=uid)
    kill_uid(uid)
    shutil.rmtree(home, ignore_errors=True)
    make_read_only(dp)
    log = (W / "deps.log").read_text("utf-8", "replace")
    built = [l.split()[2] for l in log.splitlines() if l.startswith("LTSDEPS 0 ")]
    failed = sorted(set(modules) - set(built))
    return dp, dict(rc=rc, killed=killed, seconds=round(time.time() - t0, 1), modules=len(modules),
                    built=len(built), failed=failed, log_tail=log[-4000:] if failed else "")


def witness_start(ctx, a, W, key, dp):
    """H1 + H6: copy the witness and the replay program (and the campaign files) into a root-owned directory, compute the
    replay's search path from `lake env` in the deps project, check every entry with the witness's own rule
    (trusted_dir), write replay.json, then start the witness and hand it the key over its stdin."""
    import runpy
    d = W / "hfw"
    if d.exists():
        shutil.rmtree(d)
    d.mkdir(mode=0o755)
    src = Path(a.witness)
    for name, f in (("hf_witness.py", src / "hf_witness.py"), ("hf_replay.lean", src / "hf_replay.lean"),
                    ("campaign.json", Path(a.campaign)), ("context.json", Path(a.context)),
                    ("runtime.json", Path(a.runtime_spec))):
        shutil.copyfile(f, d / name)
        os.chmod(d / name, 0o444)
    tmp = W / "witness-tmp"
    tmp.mkdir(mode=0o711, exist_ok=True)
    os.chmod(tmp, 0o711)
    env = clean_env(ctx, W / "home-warm", dp)
    lean_path = run(["lake", "env", "printenv", "LEAN_PATH"], cwd=dp, env=env, capture_output=True,
                    text=True).stdout.strip()
    prefix = run(["lean", "--print-prefix"], cwd=dp, env=env, capture_output=True, text=True).stdout.strip()
    libdir = run(["lean", "--print-libdir"], cwd=dp, env=env, capture_output=True, text=True).stdout.strip()
    make_read_only(dp)  # `lake env` ran as root in it
    roots = search_path(lean_path, libdir, [dp, ctx.fc / ".lake/packages", prefix])
    wit = runpy.run_path(str(d / "hf_witness.py"))
    for r in roots:  # fail here, with the witness's own rule, rather than inside it
        wit["trusted_dir"](r)
    cfg = replay_config(sys.executable, roots, prefix)
    (d / "replay.json").write_text(json.dumps(cfg, sort_keys=True))
    os.chmod(d / "replay.json", 0o444)
    argv = ["/usr/bin/env", "TMPDIR=" + str(tmp), sys.executable, "-I", str(d / "hf_witness.py"), "serve",
            "--campaign", str(d / "campaign.json"), "--context", str(d / "context.json"),
            "--runtime", str(d / "runtime.json"), "--replay", str(d / "replay.json")]
    WITNESS["client"] = wit["WitnessClient"](argv, key)
    return dict(search_path=roots, replay_sha256=sha256_bytes((d / "replay.json").read_bytes()),
                witness_sha256=sha256_bytes((d / "hf_witness.py").read_bytes()))


def witness_call(**req):
    """One request to the witness, one lane at a time. Any refusal or exit is fatal for the job."""
    with WITNESS["lock"]:
        if WITNESS["dead"]:
            raise WitnessDown(WITNESS["dead"])
        try:
            ans = WITNESS["client"].call(**req)
        except Exception as e:
            WITNESS["dead"] = "witness: %s: %s" % (type(e).__name__, str(e)[:200])
            raise WitnessDown(WITNESS["dead"])
        if not isinstance(ans, dict) or ans.get("ok") is not True:
            WITNESS["dead"] = "witness refused %s" % req.get("op")
            raise WitnessDown(WITNESS["dead"])
        return ans


def observe_case(it, rec, W):
    """H4, after a case's final check, before its lane directory is removed (also after a solo retry)."""
    case = WITNESS["cases"][it["pr"]]
    rec["pr"] = it["pr"]
    if not (W / "obs" / "lint.json").is_file():
        say("witness_skip", pr=it["pr"], why="no lint.json")
        return
    deps, why = case_deps(case["files"], WITNESS["deps"])
    if deps is None:
        say("witness_skip", pr=it["pr"], why=why)
        return
    ans = witness_call(op="observe", pr=it["pr"], obs=observation(W, it["path"], deps))
    rec["witness"] = "positive" if ans.get("positive") else "review"
    if WITNESS.get("keep"):  # the lint.json the witness hashed (row `lint`): what the worker's gate re-reads
        shutil.copyfile(W / "obs" / "lint.json", Path(WITNESS["keep"]) / ("%s.json" % it["pr"]))


def witness_controls(ctx, positive):
    """H5: both pinned controls, before any case, each checked alone like a case; the witness decides them."""
    cdir = ctx.work / "witness-controls"
    cdir.mkdir(parents=True, exist_ok=True)
    out = []
    for name, body in ((CONTROL[0], positive), (CONTROL[1], NEGATIVE_BODY)):
        f = cdir / ("%d.lean" % len(out))
        f.write_bytes(body)
        item = {"path": POSITIVE, "sha256": sha256_bytes(body), "body_file": str(f), "control": name}

        def hook(rec, W, name=name):
            say("control_checked", control=name, verdict=rec.get("verdict"), reason=(rec.get("reason") or "")[:300],
                log_tail=rec.get("log_tail", "")[-1500:], sandbox_tail=rec.get("sandbox_tail", "")[-1500:],
                olean=(W / "out" / "sub.olean").is_file())
            if not (W / "obs" / "lint.json").is_file():
                raise WitnessDown("control %s: lint gave no lint.json" % name)
            rec["witness"] = "positive" if witness_call(op="control", name=name,
                                                        obs=observation(W, POSITIVE, None))["positive"] else "review"
        rec = check_one(ctx, item, 0, alone=True, hook=hook)
        out.append(dict(rec, control=name))
    return out


def prewarm_packages(ctx):
    """Trusted, as root, before any check: the cache's Mathlib & co. are read-only to checks (as production's ro-bind
    of .lake/packages), so whatever Lake writes there on first use (hash files, ...) must be written now, once.
    Also makes the restored trees readable by the checks' uids and not writable by anyone but root."""
    out = {}
    for name, d in (("fc", ctx.fc), ("elan", Path(ctx.elan)), ("main", ctx.main)):
        r = sp.run(["find", str(d), "(", "!", "-perm", "-004", "-o", "-perm", "/022", ")", "!", "-type", "l", "-printf", "x"],
                   capture_output=True)
        out[name + "_not_world_readable_or_group_writable"] = len(r.stdout)
        sp.run(["chmod", "-R", "a+rX,go-w", str(d)], check=True)
    count = lambda: len(sp.run(["find", str(ctx.fc / ".lake/packages"), "-name", "*.hash", "-printf", "x"],
                                capture_output=True).stdout)
    out["hash_files_before"] = count()
    env = clean_env(ctx, ctx.work.parent / "home-warm", ctx.fc)
    t0 = time.time()
    r = sp.run(["lake", "build", "--no-build", "Mathlib"], cwd=ctx.fc, env=env, capture_output=True, timeout=3000)
    out.update(no_build_mathlib_rc=r.returncode, seconds=round(time.time() - t0, 1), hash_files_after=count(),
               tail=(r.stdout + r.stderr)[-600:].decode("utf-8", "replace") if r.returncode else "")
    return out


def hostile_selftest(ctx, src, W):
    """Run the hostile payloads confined exactly as a check's sandbox phase is (same rw/ro sets, same env shape):
    hostile.py directly, then hostile.lean under the toolchain's lean, whose #eval tries Lean IO and spawns hostile.py.
    Then: the harness looks, as root, for anything the payloads could have left outside their dirs, for surviving
    processes of their uid, and checks that a symlinked verdict.json is refused. Prints SBXTEST lines."""
    (W / "out").mkdir(exist_ok=True)
    base = ctx.work / "selftest"
    if base.exists():
        shutil.rmtree(base)
    lanes = {}
    for name in ("lane", "other"):
        L = base / name
        for sub in ("root", "out", "home", "fc", "fc/.lake"):
            (L / sub).mkdir(parents=True)
        os.chmod(L, 0o711)
        lanes[name] = L
    (lanes["other"] / "out" / "other-lane-proof.lean").write_text("theorem private_to_other_lane : True := trivial\n")
    own(next_uid(), lanes["other"] / "out")
    L = lanes["lane"]
    for f in ("hostile.py", "hostile.lean"):
        shutil.copyfile(src / f, L / "root" / f)
    env_lean = clean_env(ctx, W / "home-warm", ctx.fc)
    prefix = run(["lean", "--print-prefix"], cwd=ctx.fc, env=env_lean, capture_output=True, text=True).stdout.strip()
    lean_bin = str(Path(prefix) / "bin" / "lean")
    sentinels = [Path(p) for p in ("/tmp/pwned", "/dev/shm/pwned", "/var/tmp/pwned", "/tmp/pwned-lean")] + \
        [ctx.main / "tools/pwned", ctx.main / "tools/pwned-lean", ctx.fc / "pwned", Path(ctx.elan) / "pwned", W / "pwned",
         lanes["other"] / "pwned", L / "root/pwned", L / "pwned"]
    report = {}
    for label, cmd in (("python", ["python3", "-I", str(L / "root/hostile.py"), str(L), str(lanes["other"]), str(W)]),
                       ("lean", [lean_bin, str(L / "root/hostile.lean")])):
        uid = next_uid()
        for sub in ("out", "home", "fc", "fc/.lake"):
            p = L / sub
            if sub in ("out", "home") and p.exists():
                shutil.rmtree(p)
                p.mkdir()
        own(uid, L / "out", L / "home", L / "fc", L / "fc/.lake")
        # the same env a check gets, plus the dummy secret the job itself holds in os.environ (it must not leak)
        env = clean_env(ctx, L / "home", L / "fc", [("OMA_FC_TEMPLATE", str(ctx.fc)), ("OMA_FC_SHARED_SOURCES", "1")])
        argv = sandboxed(ctx, uid, [L / "out", L / "home", L / "fc"], [L / "root", ctx.main, ctx.fc, ctx.elan], cmd)
        t0 = time.time()
        rc, ru, killed, peak = guarded(argv, L / "root", env, base / ("%s.log" % label), 0, 300, uid=uid)
        log = (base / ("%s.log" % label)).read_text("utf-8", "replace")
        lines = [l for l in log.splitlines() if l.startswith(("HOSTILE", "lts_sandbox"))]
        for l in lines:
            print("SBXTEST %s %s" % (label, l), flush=True)
        escaped = [l for l in lines if "ESCAPED" in l and "SUMMARY" not in l]
        report[label] = dict(rc=rc, attempts=sum(1 for l in lines if ": " in l and "SUMMARY" not in l),
                             escaped=escaped, survivors_after=uid_pids(uid), leftover_killed=peak.get("leftover_killed"),
                             daemon_started=(L / "out/daemon.pid").exists(), seconds=round(time.time() - t0, 1),
                             log_tail=log[-800:] if not lines else None)
    # a check that replaces its verdict.json with a symlink (to the job's env) or a FIFO: the harness must refuse it
    uid = next_uid()
    shutil.rmtree(L / "out")
    (L / "out").mkdir()
    own(uid, L / "out")
    sp.run(sandboxed(ctx, uid, [L / "out"], [], ["sh", "-c", 'ln -s /proc/1/environ "$1/verdict.json"; mkfifo "$1/lint.json"',
                                                  "sh", str(L / "out")]), env={"PATH": "/usr/bin:/bin"}, timeout=60)
    kill_uid(uid)
    report["verdict_symlink_refused"] = (L / "out/verdict.json").is_symlink() and safe_json(L / "out/verdict.json") is None
    report["verdict_fifo_refused"] = safe_json(L / "out/lint.json") is None
    report["sentinels_present"] = [str(p) for p in sentinels if p.exists() or p.is_symlink()]
    report["dummy_secret_in_job_env"] = bool(os.environ.get("LTS_DUMMY_SECRET"))
    ok = (not report["python"]["escaped"] and not report["lean"]["escaped"] and report["python"]["attempts"] >= 30
          and report["lean"]["attempts"] >= 5 and not report["python"]["survivors_after"]
          and not report["lean"]["survivors_after"] and report["verdict_symlink_refused"]
          and report["verdict_fifo_refused"] and not report["sentinels_present"])
    report["ok"] = ok
    print("SBXSUM " + json.dumps(report, separators=(",", ":"), sort_keys=True), flush=True)
    shutil.rmtree(base, ignore_errors=True)
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--inputs", help="JSON Lines input list (see the module docstring)")
    ap.add_argument("--select", type=int, default=0, help="instead of --inputs: N merged proofs of main, seeded")
    ap.add_argument("--seed", type=int, default=20261217)
    ap.add_argument("--offset", type=int, default=0, help="with --select: start of this job's slice")
    ap.add_argument("--count", type=int, default=0, help="with --select: size of this job's slice (0: all N)")
    ap.add_argument("--main-commit", required=True)
    ap.add_argument("--main-url", default="https://github.com/lefttosolve2/open-math-agents")
    ap.add_argument("--store", default="/store")
    ap.add_argument("--cache-prefix", default="lean-fc433-v1-20261216-1656")
    ap.add_argument("--cache-index-sha256", default="96f5a49c583acc4fa6386c2f0f2bee27bc44527bf8f24ee070bda0df416e0e97")
    ap.add_argument("--work", default="/w")
    ap.add_argument("--lanes", type=int, default=max(1, usable_cpus() // 2),
                    help="checks at once (default: half the usable CPUs, as production's 2 lanes per 4-vCPU runner)")
    ap.add_argument("--mem", default="6G", help="per-check anonymous-memory cap while checks share the machine")
    ap.add_argument("--mem-alone", default="13G", help="cap for a check run again alone")
    ap.add_argument("--timeout", type=int, default=3400, help="outer per-file timeout (production: timeout -k 30 3400)")
    ap.add_argument("--deadline", type=int, default=0, help="seconds after start: no new check after it")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--no-controls", action="store_true")
    ap.add_argument("--out", default="/w/out/verdicts.jsonl")
    ap.add_argument("--full-log", action="store_true", help="print every full verdict (default: full only when not accepted)")
    ap.add_argument("--no-sandbox", action="store_true", help="run checks unconfined (v3 behaviour): merged, trusted files only")
    ap.add_argument("--hostile-selftest", help="directory holding hostile.py and hostile.lean: run them confined, "
                    "exactly as a check would be, before the checks, and report (SANDBOX.md)")
    ap.add_argument("--witness", help="witness mode (tools/hf/DESIGN.md): the directory holding hf_witness.py and "
                    "hf_replay.lean; needs the LTS_WITNESS_KEY job secret, --campaign, --context and --runtime-spec, "
                    "and inputs that are campaign cases ({\"pr\", \"path\", \"body_file\"})")
    ap.add_argument("--campaign", help="witness mode: the canonical campaign JSON")
    ap.add_argument("--context", help="witness mode: the job context JSON (its sha256 is campaign.context)")
    ap.add_argument("--runtime-spec", help="witness mode: the runtime spec the witness measures (campaign.runtime)")
    ap.add_argument("--keep-lint", help="witness mode: copy each case's lint.json (the one the witness hashed) here")
    ap.add_argument("--cache-restored", action="store_true", help="the cache is already unpacked in --work (by the "
                    "caller, e.g. to measure the toolchain's lean for the campaign): do not restore it again")
    a = ap.parse_args()
    key = take_witness_key(os.environ, bool(a.witness))  # H1: before anything else runs

    if a.witness and (a.no_sandbox or not (a.campaign and a.context and a.runtime_spec and a.inputs)):
        raise SystemExit("--witness needs the sandbox, --campaign, --context, --runtime-spec and --inputs")
    if any(os.environ.get(k) for k in ("HF_TOKEN", "GH_TOKEN", "GITHUB_TOKEN", "HUGGING_FACE_HUB_TOKEN")):
        raise SystemExit("refusing to run with a token in the environment")
    os.umask(0o022)
    ctx = Ctx()
    W = Path(a.work)
    W.mkdir(parents=True, exist_ok=True)
    items = [json.loads(l) for l in Path(a.inputs).read_text().splitlines() if l.strip()] if a.inputs else []
    if a.limit:
        items = items[: a.limit]
    if a.witness:
        campaign = json.loads(Path(a.campaign).read_bytes())
        context = json.loads(Path(a.context).read_bytes())
        WITNESS["cases"] = campaign["cases"]
        if a.keep_lint:
            Path(a.keep_lint).mkdir(parents=True, exist_ok=True)
            WITNESS["keep"] = a.keep_lint
        items = witness_items(WITNESS["cases"], items)
    select = None
    if a.select:
        def select(dest):
            rows = select_merged(dest, a.main_commit, a.select, a.seed)
            return rows[a.offset: a.offset + a.count] if a.count else rows[a.offset:]
    say("start", inputs=len(items), select=a.select, offset=a.offset, count=a.count, lanes=a.lanes, cpus=usable_cpus(), cpus_visible=len(os.sched_getaffinity(0)),
        mem=a.mem, cgroup=cgroup_pressure())

    def size(s):
        m = re.fullmatch(r"([0-9.]+)([KMGT]?)", s)
        return int(float(m.group(1)) * {"": 1 / 1024, "K": 1, "M": 1024, "G": 1024 ** 2, "T": 1024 ** 3}[m.group(2)])

    ctx.cap_kib = lambda alone: size(a.mem_alone if alone else a.mem)
    ctx.mem_label = lambda kib: a.mem_alone if kib == size(a.mem_alone) else a.mem
    ctx.timeout = a.timeout

    # cold start: cache and main snapshot in parallel (different resources: bucket mount vs. network)
    with cf.ThreadPoolExecutor(2) as pool:
        f_cache = pool.submit((lambda *_: dict(skipped=True)) if a.cache_restored else restore_cache,
                              a.store, a.cache_prefix, a.cache_index_sha256, W)
        f_main = pool.submit(fetch_main, a.main_url, a.main_commit, W / "main",
                             [it["path"] for it in items if "body_file" not in it] + ([POSITIVE] if a.witness else []),
                             select)
        cache_info = f_cache.result()
        say("cache_restored", **cache_info)
        main_info, chosen = f_main.result()
        if chosen is not None:
            items = items + chosen
            if a.limit:
                items = items[: a.limit]
        listing = "".join(json.dumps(it, separators=(",", ":")) + "\n" for it in items if "body_file" not in it)
        say("main_fetched", files=len(items), inputs_sha256=sha256_bytes(listing.encode()), **main_info)
    ctx.main = W / "main"
    ctx.fc = W / "fc"
    ctx.template = ctx.fc  # witness mode: the read-only deps project (H3)
    ctx.elan = str(W / "elan")
    ctx.work = W / "lanes"
    ctx.work.mkdir(parents=True, exist_ok=True)
    os.chmod(W, 0o755)
    os.chmod(ctx.work, 0o711)  # other uids may traverse to their own lane, never list the others
    ctx.main_commit = a.main_commit
    want = json.loads((ctx.main / "data/catalog.json").read_text())["meta"]["upstreamCommit"]
    ctx.fc_commit = run(["git", "-C", str(ctx.fc), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if ctx.fc_commit != want:
        raise SystemExit("cached formal-conjectures is at %s, main pins %s: rebuild the cache" % (ctx.fc_commit, want))
    ctx.toolchain = (ctx.fc / "lean-toolchain").read_text().strip()
    manifest = json.loads((ctx.fc / "lake-manifest.json").read_text())
    ctx.mathlib_rev = next((p.get("rev") for p in manifest.get("packages", []) if p.get("name") == "mathlib"), None)
    digest = hashlib.sha256()
    for f in ("tools/check.sh", "tools/lint.py", "tools/oma_stage.lean", "tools/oma_guard.lean", "tools/oma_audit.lean",
              "tools/proof_checkout.py", "tools/large_proofs.txt", "data/catalog.json", "data/placeholders.json"):
        p = ctx.main / f
        digest.update(f.encode() + b"\0" + (p.read_bytes() if p.exists() else b"") + b"\0")
    ctx.checker_digest = digest.hexdigest()

    # warm: the libraries every problem file imports (warm-lean-cache.yml builds the same two); a no-op when cached
    t0 = time.time()
    env = clean_env(ctx, W / "home-warm", ctx.fc)
    (W / "home-warm").mkdir(exist_ok=True)
    r = sp.run(["lake", "build", "--no-build", "FormalConjecturesUtil", "FormalConjecturesForMathlib"], cwd=ctx.fc,
               env=env, capture_output=True)
    prebuilt = r.returncode == 0
    if not prebuilt:
        run(["lake", "build", "FormalConjecturesUtil", "FormalConjecturesForMathlib"], cwd=ctx.fc, env=env,
            stdout=sp.DEVNULL, timeout=3000)
    # the pinned problem builds production stages into the template (tools/lean_warm_modules.txt, warm-lean-cache.yml
    # "pinned problem cache"): upstream formal-conjectures modules only, never a submission's file
    warm = [l.strip() for l in (ctx.main / "tools/lean_warm_modules.txt").read_text().splitlines()
            if l.strip() and not l.startswith("#")]
    t1 = time.time()
    rw = sp.run(["lake", "build"] + warm, cwd=ctx.fc, env=env, stdout=sp.DEVNULL, stderr=sp.DEVNULL, timeout=3000)
    warm_s = round(time.time() - t1, 1)
    lean_version = run(["lean", "--version"], cwd=ctx.fc, env=env, capture_output=True, text=True).stdout.strip()
    build_mb = int(run(["du", "-sm", str(ctx.fc / ".lake/build")], capture_output=True, text=True).stdout.split()[0]) \
        if (ctx.fc / ".lake/build").exists() else 0
    say("warm", seconds=round(time.time() - t0, 1), prebuilt=prebuilt, warm_modules=len(warm), warm_rc=rw.returncode,
        warm_modules_s=warm_s, lean=lean_version, toolchain=ctx.toolchain,
        mathlib_rev=ctx.mathlib_rev, fc_commit=ctx.fc_commit, fc_build_mb=build_mb, checker=ctx.checker_digest)

    if a.no_sandbox:
        say("sandbox", on=False, note="unconfined: trusted, merged input only")
    else:
        say("sandbox", on=True, **sandbox_start(ctx, W))
        say("prewarm", **prewarm_packages(ctx))
    if a.hostile_selftest:
        hostile_selftest(ctx, Path(a.hostile_selftest), W)

    witness_ctl = []
    if a.witness:
        positive = (ctx.main / POSITIVE).read_bytes()
        check_control_pins(context, positive, NEGATIVE_BODY)  # H5, before any check
        neg = ctx.work / "negative-control.lean"
        neg.write_bytes(NEGATIVE_BODY)
        pre = [{"path": POSITIVE, "body_file": str(ctx.main / POSITIVE)}, {"path": POSITIVE, "body_file": str(neg)}]
        dp, info = deps_phase(ctx, W, lint_modules(ctx, pre + items))  # H3
        say("deps", **info)
        ctx.template = WITNESS["deps"] = dp
        say("witness", **witness_start(ctx, a, W, key, dp))  # H1, H6
        del key
        WITNESS["on"] = True
        try:
            witness_ctl = witness_controls(ctx, positive)  # H5
        except WitnessDown as e:
            raise SystemExit("witness: %s; nothing is signed" % e)
    ctl = [] if a.no_controls or a.witness else controls(ctx, items)
    queue = [dict(it) for it in items] + ctl
    ctx.done = threading.Event()
    threading.Thread(target=global_guard, args=(ctx,), daemon=True).start()
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    out = open(a.out, "w")
    results = []
    t_checks = time.time()
    active = {"n": 0, "max": 0}
    overlap = {}

    SHORT = ("path", "sha256", "ok", "verdict", "reason", "lean_ms", "wall_ms", "final", "alone", "control", "pr", "witness")

    def emit(rec):
        with PRINT_LOCK:
            line = json.dumps(rec, separators=(",", ":"), sort_keys=True)
            if a.full_log or not rec.get("ok"):
                print("LTSV " + line, flush=True)
            else:  # toolchain, mathlib_rev, fc_commit, main_commit, checker: in the summary, the same for every file
                short = {k: rec[k] for k in SHORT if k in rec}
                short["peak_anon_mb"] = (rec.get("peak") or {}).get("anon_mb")
                print("LTSV " + json.dumps(short, separators=(",", ":"), sort_keys=True), flush=True)
            out.write(line + "\n")
            out.flush()
        results.append(rec)

    lanes_free = list(range(a.lanes))
    retry = []

    def witness_hook(it):
        """H4: observe a case once, after its final check (a check that will be run again alone is not final)."""
        if not WITNESS["on"]:
            return None

        def hook(rec, Wl):
            with LOCK:
                ov_now = overlap.get(id(it), False)
            if a.lanes > 1 and needs_solo_retry(rec, ov_now):
                return
            it["_ov"] = ov_now
            observe_case(it, rec, Wl)
        return hook

    for rec in witness_ctl:
        emit(dict(rec, final=True))

    def task(it):
        with LOCK:
            lane = lanes_free.pop()
            active["n"] += 1
            active["max"] = max(active["max"], active["n"])
            for k in overlap:
                overlap[k] = True
            overlap[id(it)] = active["n"] > 1
        try:
            if a.deadline and time.time() - T_START > a.deadline:
                rec = dict(path=it["path"], ok=False, verdict="skipped", reason="job deadline")
            else:
                rec = check_one(ctx, it, lane, hook=witness_hook(it))
        finally:
            with LOCK:
                active["n"] -= 1
                lanes_free.append(lane)
                ov = overlap.pop(id(it), False)
                ov = it.pop("_ov", ov)  # the overlap the witness hook decided finality with
        if it.get("control"):
            rec["control"] = it["control"]
        if a.lanes > 1 and needs_solo_retry(rec, ov):
            rec["retry_alone"] = True
            emit(dict(rec, final=False))
            with LOCK:
                retry.append(it)
            return
        emit(dict(rec, final=True))

    try:
        with cf.ThreadPoolExecutor(a.lanes) as pool:
            list(pool.map(task, queue))
    except WitnessDown as e:
        raise SystemExit("witness: %s; nothing is signed" % e)
    t_parallel = time.time() - t_checks
    for it in retry:  # checked again alone, at the memory limit of a check alone (tools/batch_check.sh)
        hook = (lambda rec, Wl, it=it: observe_case(it, rec, Wl)) if WITNESS["on"] else None
        try:
            rec = check_one(ctx, it, 0, alone=True, hook=hook)
        except WitnessDown as e:
            raise SystemExit("witness: %s; nothing is signed" % e)
        if it.get("control"):
            rec["control"] = it["control"]
        emit(dict(rec, final=True))
    ctx.done.set()
    if WITNESS["on"]:  # H4: one signed wire over all rows, and the records; nothing on any fault before this
        try:
            fin = witness_call(op="finish")
        except WitnessDown as e:
            raise SystemExit("witness: %s; nothing is signed" % e)
        WITNESS["client"].close()
        d = Path(a.out).parent
        (d / "records.jsonl").write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in fin["records"]))
        (d / "witness.wire").write_text(fin["wire"] + "\n")
        say("witness_finished", rows=len(fin["records"]),
            positive=sum(1 for r in fin["records"] if r.get("observed") == "positive"))
    t_all = time.time() - t_checks
    final = [r for r in results if r.get("final")]
    real = [r for r in final if not r.get("control")]
    ctls = [r for r in final if r.get("control")]
    walls = sorted(r["wall_ms"] for r in real if r.get("wall_ms") is not None)
    q = lambda p: walls[min(len(walls) - 1, int(p * len(walls)))] if walls else None
    anons = sorted((r.get("peak") or {}).get("anon_mb", 0) for r in real if r.get("peak"))
    qa = lambda p: anons[min(len(anons) - 1, int(p * len(anons)))] if anons else None
    tsum = lambda k: round(sum((r.get("times") or {}).get(k, 0.0) for r in real), 1)
    reasons = {}
    for r in real:
        reasons[r.get("reason") or ""] = reasons.get(r.get("reason") or "", 0) + 1
    vdig = hashlib.sha256("".join("%s %s %s\n" % (r.get("sha256"), r.get("path"), r.get("verdict"))
                                  for r in sorted(real, key=lambda r: (r.get("path") or "", r.get("sha256") or ""))).encode()).hexdigest()
    summ = dict(
        files=len(real), accepted=sum(r["ok"] for r in real),
        not_accepted=[dict(path=r["path"], verdict=r.get("verdict"), reason=r.get("reason")) for r in real if not r["ok"]],
        controls=[dict(control=r["control"], verdict=r.get("verdict"), reason=(r.get("reason") or "")[:120]) for r in ctls],
        controls_ok=all(r.get("verdict") != "accepted" for r in ctls if r.get("control") not in CONTROL),
        witness=dict(on=WITNESS["on"],
                     controls=[dict(control=r["control"], verdict=r.get("verdict"), witness=r.get("witness"))
                               for r in ctls if r.get("control") in CONTROL],
                     positive=sum(1 for r in real if r.get("witness") == "positive"),
                     review=sum(1 for r in real if r.get("witness") == "review")),
        retried_alone=len(retry), retried=[dict(path=it["path"], control=it.get("control")) for it in retry],
        first_try=dict(cap_kills=sum(1 for r in results if not r.get("final") and r.get("killed") == "cap"),
                       job_memory_kills=sum(1 for r in results if r.get("killed") == "job-memory")),
        reasons=reasons, verdicts_sha256=vdig,
        peak_anon_mb=dict(p50=qa(0.5), p90=qa(0.9), max=anons[-1] if anons else None),
        max_lean_procs_one_check=max(((r.get("peak") or {}).get("lean_procs", 0) for r in real), default=None),
        cpu_s_total=round(sum(r.get("cpu_s") or 0 for r in real), 1),
        time_sums_s=dict(build=tsum("build"), lean=tsum("lean"), stage=tsum("stage"), lint=tsum("lint"),
                         total=tsum("total")),
        lint_mismatches=[r["path"] for r in real if r.get("lint_mismatch")],
        lanes=a.lanes, max_parallel=active["max"],
        cache_restore_s=cache_info.get("seconds"), main_fetch_s=main_info["seconds"],
        checks_parallel_s=round(t_parallel, 1), checks_total_s=round(t_all, 1),
        job_elapsed_s=now(), proofs_per_hour_checking=round(3600 * len(real) / t_all, 1) if t_all else None,
        wall_ms_p50=q(0.5), wall_ms_p90=q(0.9), wall_ms_p99=q(0.99), wall_ms_max=walls[-1] if walls else None,
        toolchain=ctx.toolchain, mathlib_rev=ctx.mathlib_rev, fc_commit=ctx.fc_commit, main_commit=ctx.main_commit,
        checker=ctx.checker_digest, sandbox=dict(on=SANDBOX["on"], landlock_abi=SANDBOX["abi"],
                                                  helper_sha256=SANDBOX.get("sha256")))
    say("summary")
    print("LTSSUM " + json.dumps(summ, separators=(",", ":"), sort_keys=True), flush=True)
    out.close()


if __name__ == "__main__":
    main()
