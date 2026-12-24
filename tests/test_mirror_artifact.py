"""Uses test_mirror.sh's real Git fixtures and credential-checking fake R2."""
import copy
import datetime as dt
import errno
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from unittest import mock

# Standalone invocation bootstraps the same offline transport and Git fixtures.
if len(sys.argv) == 1:
    os.execvp("bash", ["bash", str(Path(__file__).with_name("test_mirror.sh")), "--artifact-only"])

root, temporary = map(Path, sys.argv[1:])
fx = temporary / "artifact-tests"
fx.mkdir()
store = fx / "store"
store.mkdir()
artifact = fx / "artifact"
script = root / "tools/mirror_snapshot.sh"
# Compare with the committed producer and its real validator, without adapters.
baseline = fx / "baseline"
baseline.mkdir()
for name in ("mirror_snapshot.sh", "mirror_manifest.py", "mirror_artifact.py"):
    source = subprocess.run([os.environ["REAL_GIT"], "-C", str(root), "show", "HEAD:tools/" + name],
                            env={**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_ALLOW_PROTOCOL": "file"},
                            check=True, capture_output=True).stdout
    (baseline / name).write_bytes(source)
default_script = baseline / script.name


def git(*args):
    return subprocess.run([os.environ["REAL_GIT"], *map(str, args)], check=True, capture_output=True, text=True).stdout.strip()


git("clone", "-q", temporary / "seed", fx / "writer")
(fx / "writer/random").write_bytes(os.urandom(2 * 1024**2))
git("-C", fx / "writer", "add", ".")
git("-C", fx / "writer", "commit", "-qm", "multipart-sized fixture")
git("clone", "-q", "--bare", fx / "writer", fx / "origin.git")
env_file = fx / "r2.env"
# Read the synthetic secrets from the inherited fixture environment, never log them.
env_file.write_text("\n".join([
    "OMA_MIRROR_R2_ACCOUNT_ID=" + "a" * 32,
    "OMA_MIRROR_R2_BUCKET=oma-mirror",
    "OMA_MIRROR_R2_ACCESS_KEY_ID=WRITEKEY",
    'OMA_MIRROR_R2_SECRET_ACCESS_KEY="$FIXTURE_WRITE_SECRET"',
]) + "\n")
env_file.chmod(0o600)
poison = fx / "must-not-source.env"
poison.write_text("exit 99\n")
poison.chmod(0o600)
clockbin = fx / "bin"
clockbin.mkdir()
real_date = shutil.which("date")
real_python = sys.executable
# Inject disk pressure only in the helper subprocess, keeping production free of test switches.
(clockbin / "python3").write_text(f'''#!{real_python}
import os, pathlib, runpy, shutil, sys
args = sys.argv[1:]
if len(args) >= 4 and args[1].endswith('/mirror_artifact.py') and args[2] in ('space', 'directory', 'stage'):
    path = args[4] if args[2] == 'stage' else args[3]
    with (pathlib.Path(os.environ['FX']) / 'calls').open('a') as log:
        log.write('disk-check ' + args[2] + ' ' + path + '\\n')
    if os.environ.get('DISK_FAIL_PATH') and path.endswith(os.environ['DISK_FAIL_PATH']):
        shutil.disk_usage = lambda p: shutil._ntuple_diskusage(100, 100, 0)
        sys.argv = args[1:]
        runpy.run_path(args[1], run_name='__main__')
        sys.exit(0)
os.execv({real_python!r}, [{real_python!r}, *args])
''')
(clockbin / "python3").chmod(0o755)
clock = (dt.datetime.now(dt.timezone.utc) - dt.timedelta(seconds=30)).strftime("%Y-%m-%dT%H:%M:%SZ")
(clockbin / "date").write_text(f'#!/usr/bin/env bash\nif [[ $* == "-u +%Y-%m-%dT%H:%M:%SZ" ]]; then echo {clock}; else exec "{real_date}" "$@"; fi\n')
(clockbin / "date").chmod(0o755)
env = dict(os.environ, FX=str(fx), CHECK_PRODUCER="1", EXPECT_GITHUB_TOKEN="1",
           OMA_MIRROR_BASE_REPO=str(fx / "writer"), OMA_MIRROR_ENV_FILE=str(env_file),
           OMA_MIRROR_GITHUB_TOKEN=os.environ["FIXTURE_TOKEN"],
           PATH=str(clockbin) + os.pathsep + os.environ["PATH"])
env.pop("OMA_MIRROR_STORE", None)
env.pop("OMA_MIRROR_SHORT_FETCH_RETRY", None)


def run(args, *, executable=script, ok=True, **extra):
    (fx / "calls").write_text("")
    run_env = {**env, "OMA_MIRROR_STATE": str(fx / "state"), **extra}
    if "--publish-dir" in args or "--dry-run" in args:
        run_env.pop("OMA_MIRROR_GITHUB_TOKEN", None)
    proc = subprocess.run(["bash", str(executable), *map(str, args)], env=run_env, capture_output=True, text=True)
    calls = (fx / "calls").read_text().splitlines()
    assert (proc.returncode == 0) == ok, (args, proc.returncode, proc.stdout, proc.stderr, calls)
    assert not list((fx / "state").glob("publish.*")), "staging leaked"
    for name in ("FIXTURE_TOKEN", "FIXTURE_BASIC", "FIXTURE_READ_SECRET", "FIXTURE_WRITE_SECRET"):
        assert os.environ[name] not in proc.stdout + proc.stderr + "\n".join(calls), "fixture credential leaked"
    return proc, calls


# No store variable: today's default must still use the signed R2 path.
run(["--base"], executable=default_script)
expected = (store / "manifest.json").read_bytes()
m = json.loads(expected)
base_key = m["base"]["url"]
base_bytes = (store / base_key).read_bytes()
run(["--base"])
assert (store / "manifest.json").read_bytes() == expected, "default R2 changed from HEAD"
assert (store / base_key).read_bytes() == base_bytes, "default R2 bundle changed from HEAD"
run(["--base"], OMA_MIRROR_STORE="dir", OMA_MIRROR_OUT=str(artifact), OMA_MIRROR_ENV_FILE=str(poison))
assert (artifact / "manifest.json").read_bytes() == expected, "manifest bytes differ from default R2"
assert (artifact / base_key).read_bytes() == base_bytes, "bundle bytes differ from default R2"
assert {p.relative_to(artifact).as_posix() for p in artifact.rglob("*") if p.is_file()} == {"manifest.json", base_key}
# The workflow's disposable source is script-owned; the caller's repo survives.
# Compare identical empty-repository starts: existing loose vs fetched packed
# objects can legitimately produce different Git bundle encodings.
git("init", "-q", "--bare", "--initial-branch=main", fx / "fresh-base.git")
run(["--base"], executable=default_script, OMA_MIRROR_BASE_REPO=str(fx / "fresh-base.git"))
fresh_expected = (store / "manifest.json").read_bytes()
fresh_key = json.loads(fresh_expected)["base"]["url"]
fresh_bytes = (store / fresh_key).read_bytes()
ephemeral = fx / "ephemeral-artifact"
proc, calls = run(["--base"], OMA_MIRROR_STORE="dir", OMA_MIRROR_OUT=str(ephemeral),
               OMA_MIRROR_EPHEMERAL_BASE="1", OMA_MIRROR_ENV_FILE=str(poison), CHECK_ARTIFACT_DISK="1")
assert (ephemeral / "manifest.json").read_bytes() == fresh_expected
assert (ephemeral / fresh_key).read_bytes() == fresh_bytes
assert (fx / "writer/.git").is_dir()
assert sum(c.startswith("fetch ") for c in calls) == 1
assert any("pack.threads=0 -c pack.windowMemory=256m bundle create" in c for c in calls)
assert any("pack.threads=0 index-pack --stdin --strict --threads=0" in c for c in calls)
assert any("fsck --connectivity-only --no-dangling" in c for c in calls)
assert not any("fsck --full" in c or c.startswith("bundle-unbundle ") for c in calls)
def phases(proc):
    lines = [line for line in proc.stderr.splitlines() if line.startswith("oma-mirror: phase=")]
    pattern = r"oma-mirror: phase=([a-z-]+) t=\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ elapsed=\d+s bytes=\d+"
    assert all(re.fullmatch(pattern, line) for line in lines), lines
    return [re.fullmatch(pattern, line)[1] for line in lines]
assert phases(proc) == ["fetch", "bundle-create", "bundle-verify", "unbundle", "object-check", "connectivity"]
timeouts = (fx / "producer-timeouts").read_text().splitlines()
assert any(c.startswith("-k 5 20410 bash ") for c in timeouts)
assert all(0 < int(c.split()[2]) <= 3600 for c in timeouts if " fetch " in c)

# Build/check use a durable unchecked directory, outside temporary publish.*.
split_state, split_output = fx / "split-state", fx / "split-artifact"
split_env = dict(OMA_MIRROR_STATE=str(split_state), OMA_MIRROR_STORE="dir",
                 OMA_MIRROR_OUT=str(split_output), OMA_MIRROR_ENV_FILE=str(poison))
proc, calls = run(["--base"], OMA_MIRROR_BASE_PHASE="build", OMA_MIRROR_EPHEMERAL_BASE="1", **split_env)
checkpoint = split_state / "unchecked"
state = json.loads((checkpoint / "unchecked.json").read_text())
assert state["status"] == "unchecked" and state["tip"] == json.loads(fresh_expected)["base"]["tip"]
assert state["sha256"] == hashlib.sha256((checkpoint / "base.bundle").read_bytes()).hexdigest()
assert state["size"] == (checkpoint / "base.bundle").stat().st_size
assert not list(split_output.iterdir()) and not list(split_state.glob("publish.*"))
assert phases(proc) == ["fetch", "bundle-create", "bundle-verify"]
assert any(c.startswith("bundle-verify ") for c in calls)
assert not any(c.startswith(("index-pack ", "fsck ", "bundle-unbundle ", "upload ")) for c in calls)
for args, executable in ((["--publish-dir", checkpoint], script),
                         (["--dry-run", checkpoint], root / "tools/mirror_publish_dir.sh")):
    _, calls = run(args, executable=executable, ok=False)
    assert not calls, "unchecked checkpoint reached publisher transport"

for case in ("missing-state", "missing-bundle", "missing-metadata", "sha", "size", "tip", "status",
             "truncated-pack", "object-syntax", "missing-link", "object-failure", "connectivity-failure"):
    test_state, output = fx / ("split-" + case), fx / ("split-out-" + case)
    dest = test_state / "unchecked"
    shutil.copytree(checkpoint, dest)
    candidate = dict(state)
    if case == "missing-state":
        shutil.rmtree(dest)
    elif case.startswith("missing-") and case != "missing-link":
        (dest / ("base.bundle" if case == "missing-bundle" else "unchecked.json")).unlink()
    elif case == "sha": candidate["sha256"] = "0" * 64
    elif case == "size": candidate["size"] += 1
    elif case == "tip": candidate["tip"] = "0" * 40
    elif case == "status": candidate["status"] = "checked"
    elif case in ("truncated-pack", "object-syntax", "missing-link"):
        if case == "truncated-pack":
            data = (dest / "base.bundle").read_bytes()[:-20]
        else:
            # Valid pack/object hashes but malformed commit syntax or an omitted tree.
            raw = [os.environ["REAL_GIT"], "-C", str(fx / "writer")]
            tree = subprocess.run([*raw, "hash-object", "-t", "tree", "-w", "--stdin"],
                                  input=b"", check=True, capture_output=True).stdout.decode().strip()
            if case == "missing-link":
                tree = git("-C", fx / "writer", "rev-parse", "main^{tree}")
            commit = f"tree {tree}\n".encode()
            if case == "missing-link":
                commit += b"author Test <t@example.test> 1 +0000\ncommitter Test <t@example.test> 1 +0000\n"
            commit += b"\nfixture\n"
            tip = subprocess.run([*raw, "hash-object", "--literally", "-t", "commit", "-w", "--stdin"],
                                 input=commit, check=True, capture_output=True).stdout.decode().strip()
            objects = f"{tip}\n" + (f"{tree}\n" if case == "object-syntax" else "")
            pack = subprocess.run([*raw, "pack-objects", "--stdout"], input=objects.encode(),
                                  check=True, capture_output=True).stdout
            data = f"# v2 git bundle\n{tip} refs/heads/main\n\n".encode() + pack
            candidate["tip"] = tip
        (dest / "base.bundle").write_bytes(data)
        candidate.update(sha256=hashlib.sha256(data).hexdigest(), size=len(data))
    if candidate != state:
        (dest / "unchecked.json").write_text(json.dumps(candidate))
    injection = {"FAIL_INDEX_PACK": "1"} if case == "object-failure" else {}
    if case == "connectivity-failure": injection = {"FAIL_CONNECTIVITY": "1"}
    proc, calls = run(["--base"], ok=False, OMA_MIRROR_BASE_PHASE="check", OMA_MIRROR_GITHUB_TOKEN="",
                      **{**split_env, "OMA_MIRROR_STATE": str(test_state), "OMA_MIRROR_OUT": str(output)}, **injection)
    assert not (output / "manifest.json").exists() and not list(test_state.glob("publish.*")), case
    assert not any(c.startswith(("fetch ", "bundle-create ", "upload ")) for c in calls), case
    if case in ("missing-state", "missing-bundle", "missing-metadata", "sha", "size", "status"):
        assert not any(c.startswith("index-pack ") for c in calls), case
    if case in ("truncated-pack", "object-syntax", "missing-link", "object-failure"):
        assert any(c.startswith("index-pack ") for c in calls) and "object-check" not in phases(proc), (case, calls, proc.stderr)

proc, calls = run(["--base"], OMA_MIRROR_BASE_PHASE="check", OMA_MIRROR_GITHUB_TOKEN="",
                  OMA_MIRROR_BASE_REPO=str(fx / "does-not-exist"), **split_env)
assert (split_output / "manifest.json").read_bytes() == fresh_expected
assert (split_output / fresh_key).read_bytes() == fresh_bytes
assert (split_output / fresh_key).samefile(checkpoint / "base.bundle"), "checkpoint copied"
assert phases(proc) == ["unbundle", "object-check", "connectivity"]
assert not any(c.startswith(("fetch ", "bundle-create ", "bundle-verify ")) for c in calls)
assert not list(split_state.glob("publish.*"))
for mode in ("--incremental", "--seed", "--publish-dir"):
    args = [mode, artifact] if mode == "--publish-dir" else [mode]
    _, calls = run(args, ok=False, OMA_MIRROR_BASE_PHASE="build")
    assert not calls

for suffix in ("no-space-output", "build.git", "new.bundle", "verify.git", fresh_key,
               "manifest.json", "no-space-output/manifest.json"):
    output = fx / "no-space-output"
    shutil.rmtree(output, ignore_errors=True)
    proc, calls = run(["--base"], ok=False, OMA_MIRROR_STORE="dir", OMA_MIRROR_OUT=str(output),
                      OMA_MIRROR_EPHEMERAL_BASE="1", DISK_FAIL_PATH=suffix)
    assert "insufficient disk space: path=" in proc.stderr and "needed=" in proc.stderr and "free=0 bytes" in proc.stderr
    assert not (output / "manifest.json").exists()
    if suffix in ("no-space-output", "build.git"):
        assert not any(c.startswith("fetch ") for c in calls)
    if suffix == "new.bundle":
        assert not any(c.startswith("bundle-create ") for c in calls)
    if suffix == "verify.git":
        assert not any(c.startswith(("bundle-unbundle ", "index-pack ")) for c in calls)

# Both base and incremental fetches use the switch; defaults retain their old policy.
for failures, success in ((1, True), (2, True), (3, False), (99, False)):
    (fx / "fetch-count").unlink(missing_ok=True)
    output = fx / f"retry-{failures}"
    proc, calls = run(["--base"], ok=success, OMA_MIRROR_STORE="dir", OMA_MIRROR_OUT=str(output),
                      OMA_MIRROR_EPHEMERAL_BASE="1", OMA_MIRROR_SHORT_FETCH_RETRY="1", FETCH_FAILURES=str(failures))
    assert sum(c.startswith("fetch ") for c in calls) == min(failures + 1, 3)
    waits = [int(c.split()[1]) for c in calls if c.startswith("sleep ")]
    assert len(waits) == min(failures, 2) and 5 <= waits[0] <= 6
    if len(waits) == 2:
        assert 15 <= waits[1] <= 18
    if not success:
        assert "GitHub fetch failed after 3 attempts" in proc.stderr
        assert not (output / "manifest.json").exists()
(fx / "fetch-count").unlink(missing_ok=True)
_, calls = run(["--base"], FETCH_FAILURES="3", OMA_MIRROR_SHORT_FETCH_RETRY="0")
assert sum(c.startswith("fetch ") for c in calls) == 4, "opt-out long retry policy changed"
(fx / "fetch-count").unlink(missing_ok=True)
_, calls = run(["--base"], ok=False, FETCH_FAILURES="3")
assert sum(c.startswith("fetch ") for c in calls) == 3, "default must stop after 3 fetch tries"
for injection in ("TRUNCATE_BUNDLE", "FAIL_BUNDLE_CREATE"):
    output = fx / ("ephemeral-" + injection)
    run(["--base"], ok=False, OMA_MIRROR_STORE="dir", OMA_MIRROR_OUT=str(output),
        OMA_MIRROR_EPHEMERAL_BASE="1", **{injection: "1"})
    assert not (output / "manifest.json").exists()
_, calls = run(["--base"], ok=False, OMA_MIRROR_STORE="dir", OMA_MIRROR_OUT=str(artifact))
assert not any(c.startswith(("fetch ", "upload ")) for c in calls), "nonempty output should fail before fetching"
proc, calls = run(["--dry-run", artifact], executable=root / "tools/mirror_publish_dir.sh", OMA_MIRROR_ENV_FILE=str(poison))
assert "manifest.json LAST" in proc.stdout and base_key in proc.stdout and not calls

shutil.rmtree(store)
store.mkdir()
_, calls = run(["--publish-dir", artifact])
assert (store / "manifest.json").read_bytes() == expected
assert (store / base_key).read_bytes() == base_bytes
assert [c for c in calls if c.startswith("upload ")] == ["upload " + base_key, "upload manifest.json"]
assert not any(c.startswith(("fetch ", "clone ", "delete ")) for c in calls)

# The new entry point uses the very same multipart initiation/verification path.
shutil.rmtree(store)
store.mkdir()
_, calls = run(["--publish-dir", artifact], OMA_MIRROR_MULTIPART_MB="1")
assert "initiate " + base_key in calls and "complete " + base_key in calls
published = calls.index("upload manifest.json")
assert "head " + base_key in calls[:published] and "download " + base_key in calls[:published]
assert "stream " + base_key in calls[:published]
_, calls = run(["--publish-dir", artifact], ok=False, OMA_MIRROR_MULTIPART_MB="1", BAD_HEAD_SIZE="1")
assert "upload manifest.json" not in calls and (store / "manifest.json").read_bytes() == expected
for injection in ("BAD_STREAM_HASH", "SHORT_STREAM", "LONG_STREAM", "FAILED_STREAM", "REDIRECT_READ"):
    _, calls = run(["--publish-dir", artifact], ok=False, OMA_MIRROR_MULTIPART_MB="1",
                   **{injection: base_key if injection == "REDIRECT_READ" else "1"})
    assert "upload manifest.json" not in calls and (store / "manifest.json").read_bytes() == expected

# Every rejection precedes all R2 requests, including GET. Tamper both content
# and metadata; extra hidden files/empty directories and symlinks also fail.
for case in ("hash", "size", "missing", "extra", "directory", "symlink", "manifest-symlink", "url", "tip", "bool-size", "fields", "duplicate", "future"):
    bad = fx / ("bad-" + case)
    shutil.copytree(artifact, bad)
    b = bad / base_key
    candidate = copy.deepcopy(m)
    if case == "hash":
        data = bytearray(b.read_bytes()); data[-1] ^= 1; b.write_bytes(data)
    elif case == "size":
        b.write_bytes(b.read_bytes() + b"!")
    elif case == "missing":
        b.unlink()
    elif case == "extra":
        (bad / ".hidden").write_text("extra")
    elif case == "directory":
        (bad / "extra").mkdir()
    elif case == "symlink":
        b.unlink(); b.symlink_to(artifact / base_key)
    elif case == "manifest-symlink":
        (bad / "manifest.json").unlink(); (bad / "manifest.json").symlink_to(artifact / "manifest.json")
    elif case == "url":
        candidate["base"]["url"] = "../outside.bundle"
    elif case == "tip":
        candidate["base"]["tip"] = "0" * 40
    elif case == "bool-size":
        candidate["base"]["size"] = True
    elif case == "fields":
        del candidate["fetched_at"]
    elif case == "future":
        candidate["fetched_at"] = "2099-01-01T00:00:00Z"
    if candidate != m:
        (bad / "manifest.json").write_text(json.dumps(candidate))
    if case == "duplicate":
        (bad / "manifest.json").write_text(expected.decode().rstrip()[:-1] + ', "failures": 0}')
    for args, executable in ((["--publish-dir", bad], script), (["--dry-run", bad], root / "tools/mirror_publish_dir.sh")):
        _, calls = run(args, executable=executable, ok=False)
        assert not calls, (case, calls)
    assert (store / "manifest.json").read_bytes() == expected

# Same-tip timestamp rollback and missing/invalid current state must fail closed.
newer = copy.deepcopy(m)
newer["fetched_at"] = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
for live in (json.dumps(newer).encode(), b"{}"):
    (store / "manifest.json").write_bytes(live)
    _, calls = run(["--publish-dir", artifact], ok=False)
    assert not any(c.startswith("upload ") for c in calls)
    assert (store / "manifest.json").read_bytes() == live
(store / "manifest.json").write_bytes(expected)
for status in ("409", "412"):
    (fx / "manifest-conflicts").unlink(missing_ok=True)
    _, calls = run(["--publish-dir", artifact], MANIFEST_CONFLICTS="2", MANIFEST_CONFLICT_STATUS=status)
    assert calls.count("conflict manifest.json") == 2 and calls.count("upload " + base_key) == 1
_, calls = run(["--publish-dir", artifact], ok=False, RACE_MANIFEST="1")
assert calls.count("conflict manifest.json") == 3 and "upload manifest.json" not in calls
_, calls = run(["--publish-dir", artifact], ok=False, LOST_MANIFEST_REPLY="1")
assert calls.count("upload manifest.json") == 1, "ambiguous PUT retried"

# A connected incremental is published before the manifest; a different existing
# packing cannot be adopted by rewriting this artifact's manifest.
chain_dir = fx / "chain-artifact"
shutil.copytree(artifact, chain_dir)
(fx / "writer/new").write_text("new commit\n")
git("-C", fx / "writer", "add", ".")
git("-C", fx / "writer", "commit", "-qm", "new commit")
tip = git("-C", fx / "writer", "rev-parse", "main")
start = m["base"]["tip"]
key = f"inc/{start[:12]}-{tip[:12]}.bundle"
(chain_dir / "inc").mkdir()
git("-C", fx / "writer", "bundle", "create", chain_dir / key, start + "..refs/heads/main")
data = (chain_dir / key).read_bytes()
chain = copy.deepcopy(m)
chain["chain"] = [dict(url=key, sha256=hashlib.sha256(data).hexdigest(), size=len(data), **{"from": start, "to": tip})]
(chain_dir / "manifest.json").write_text(json.dumps(chain))
# Simulate hz1 publishing while the base bytes are uploading: the second live
# read must reject the old candidate, without bridging or rewriting it.
git("-C", fx / "writer", "push", "-q", fx / "origin.git", "main")
(fx / "concurrent-tip").write_text(tip)
(fx / "concurrent-manifest").write_text(json.dumps(chain))
(store / "inc").mkdir(exist_ok=True)
shutil.copyfile(chain_dir / key, store / key)
_, calls = run(["--publish-dir", artifact], ok=False, ADVANCE_DURING_BASE="1")
assert "upload " + base_key in calls and "upload manifest.json" not in calls
assert (store / "manifest.json").read_bytes() == (chain_dir / "manifest.json").read_bytes()
(store / key).unlink()
_, calls = run(["--publish-dir", chain_dir])
assert calls.index("upload " + key) < calls.index("upload manifest.json")
assert (store / "manifest.json").read_bytes() == (chain_dir / "manifest.json").read_bytes()
run(["--publish-dir", chain_dir])  # Identical existing incremental is verified.
before = (store / "manifest.json").read_bytes()
(store / key).write_bytes(b"!" * len(data))
_, calls = run(["--publish-dir", chain_dir], ok=False)
assert "upload manifest.json" not in calls and (store / "manifest.json").read_bytes() == before
(store / key).write_bytes(data)
# The old artifact cannot replace the newer chain or a persistent local watermark.
_, calls = run(["--publish-dir", artifact], ok=False)
assert not any(c.startswith("upload ") for c in calls)
(store / "manifest.json").unlink()
_, calls = run(["--publish-dir", artifact], ok=False)
assert not any(c.startswith("upload ") for c in calls)

# Run provenance validation is offline and rejects wrong IDs, forks, branches,
# workflows, PR events, failed/incomplete runs, and missing fields.
spec = importlib.util.spec_from_file_location("mirror_artifact", root / "tools/mirror_artifact.py")
sys.dont_write_bytecode = True
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
payload = b"x" * (3 * 1024**2 + 7)
class BoundedStream(io.BytesIO):
    def read(self, count=-1):
        assert 0 < count <= 1024**2, "unbounded stream read"
        return super().read(count)
module.verify_stream(BoundedStream(payload), hashlib.sha256(payload).hexdigest(), len(payload))
disk_paths = [fx / "mnt", fx / "root"]
for path in disk_paths:
    path.mkdir()
for free, chosen in (((24, 30), 0), ((23, 24), 1), ((12, 23), None)):
    usage = lambda p: shutil._ntuple_diskusage(30 * 1024**3, 0, free[disk_paths.index(p)] * 1024**3)
    try:
        actual = module.workspace(disk_paths, disk_usage=usage)
        assert chosen is not None and actual == disk_paths[chosen]
    except ValueError:
        assert chosen is None

# No allocation on the destination filesystem before the gate; exact byte diagnostics.
missing = fx / "missing-parent/child"
with mock.patch.object(module.shutil, "disk_usage", return_value=shutil._ntuple_diskusage(100, 100, 0)):
    try:
        module.prepare_directory(missing)
        raise AssertionError("full filesystem accepted")
    except ValueError as exc:
        assert str(missing) in str(exc) and f"needed={module.HEADROOM_BYTES}" in str(exc) and "free=0 bytes" in str(exc)
assert not missing.parent.exists()

stage_source = fx / "stage-source.bundle"
stage_target = fx / "stage-target/bundle"
stage_payload = b"verified fixture bundle"
stage_sha = hashlib.sha256(stage_payload).hexdigest()
stage_size = len(stage_payload)
def partial_copy(src, dst, **kwargs):
    dst.write(b"partial")
    raise OSError(errno.ENOSPC, "filesystem filled during copy")


for method in ("link", "rename", "copy", "copy-error", "no-space", "corrupt", "wrong-size", "io-error"):
    stage_source.write_bytes(stage_payload)
    stage_target.unlink(missing_ok=True)
    link = mock.DEFAULT if method in ("link", "corrupt", "wrong-size") else OSError(errno.EPERM, "no hardlinks")
    if method == "io-error":
        link = OSError(errno.EIO, "I/O failure")
    rename = mock.DEFAULT if method == "rename" else OSError(errno.EXDEV, "other filesystem")
    free = module.HEADROOM_BYTES if method == "no-space" else 2 * module.HEADROOM_BYTES
    with mock.patch.object(module.os, "link", wraps=os.link, side_effect=None if link is mock.DEFAULT else link), \
         mock.patch.object(module.os, "rename", wraps=os.rename, side_effect=None if rename is mock.DEFAULT else rename) as move, \
         mock.patch.object(module.shutil, "disk_usage", return_value=shutil._ntuple_diskusage(free, 0, free)), \
         mock.patch.object(module.shutil, "copyfileobj", wraps=shutil.copyfileobj,
                           side_effect=partial_copy if method == "copy-error" else None) as copy_file:
        bad = method in ("copy-error", "no-space", "corrupt", "wrong-size", "io-error")
        try:
            module.stage_file(stage_source, stage_target, "0" * 64 if method == "corrupt" else stage_sha,
                              stage_size + (method == "wrong-size"))
            assert not bad, method
        except (ValueError, OSError) as exc:
            assert bad, (method, exc)
            assert not stage_target.exists(), "failed staging left a publishable file"
            if method == "no-space":
                assert f"needed={stage_size + module.HEADROOM_BYTES}" in str(exc) and str(stage_target) in str(exc)
        assert copy_file.call_count == (method in ("copy", "copy-error"))
        if method == "link":
            assert stage_source.samefile(stage_target), "bundle copied on same filesystem"
        if method == "io-error":
            move.assert_not_called()
        if not bad:
            assert stage_target.read_bytes() == stage_payload
repository = "lefttosolve2/open-math-agents"
workflow = dict(id=123, path=".github/workflows/mirror-base.yml")
valid = dict(id=456, workflow_id=123, path=workflow["path"], head_branch="main", event="workflow_dispatch",
             status="completed", conclusion="success", head_sha="a" * 40,
             repository=dict(id=1, full_name=repository), head_repository=dict(id=1, full_name=repository))
module.verify_run(valid, workflow, repository, "456")
for field, wrong in (("id", 457), ("workflow_id", 124), ("path", "other.yml"), ("head_branch", "topic"),
                     ("event", "pull_request"), ("status", "in_progress"), ("conclusion", "failure"),
                     ("head_repository", {"id": 2, "full_name": repository}), ("repository", {})):
    try:
        module.verify_run({**valid, field: wrong}, workflow, repository, "456")
    except ValueError:
        pass
    else:
        raise AssertionError((field, "untrusted run accepted"))
assert not (fx / "violations").exists(), "transport/credential violation"
for filename in (fx / "credential-files").read_text().splitlines():
    assert not Path(filename).exists(), "credential file leaked"

# Workflow wiring stays opt-in; the cron and omitted input retain R2.
base_workflow = (root / ".github/workflows/mirror-base.yml").read_text()
publish_workflow = (root / ".github/workflows/mirror-base-publish.yml").read_text()
assert "options: [r2, artifact]" in base_workflow and "default: r2" in base_workflow
assert "github.event_name != 'workflow_dispatch' || inputs.store != 'artifact'" in base_workflow
artifact_step = base_workflow.split("      - name: Build a base artifact", 1)[1].split("      - name:", 1)[0]
assert "secrets." not in artifact_step and "OMA_MIRROR_STORE: dir" in artifact_step
assert "OMA_MIRROR_EPHEMERAL_BASE: '1'" in artifact_step
assert "OMA_MIRROR_SHORT_FETCH_RETRY: '1'" in artifact_step
assert "OMA_MIRROR_SHORT_FETCH_RETRY: ${{ vars.OMA_MIRROR_SHORT_FETCH_RETRY || '1' }}" in base_workflow
assert "retention-days: 3" in base_workflow and "compression-level: 0" in base_workflow
assert "if-no-files-found: error" in base_workflow
assert "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02" in base_workflow
subprocess.run([sys.executable, str(root / "tools/mirror_workflow.py"), "--check-base"], check=True)
assert "actions/download-artifact@d3f86a106a0bac45b974a628896c90dbdf5c8093" in publish_workflow
for workflow_text in (base_workflow, publish_workflow):
    assert "group: mirror-base\n  cancel-in-progress: false" in workflow_text
    assert "df -h / /mnt" in workflow_text and "mirror_artifact.py workspace" in workflow_text
    assert "24 GiB disk headroom" in workflow_text
    assert "${{ steps.artifact_disk.outputs.root }}/artifact" in workflow_text
assert "actions: read" in publish_workflow and "contents: read" in publish_workflow
assert publish_workflow.index("verify-run ") < publish_workflow.index("uses: actions/download-artifact")
assert publish_workflow.index("--dry-run ") < publish_workflow.index("secrets.OMA_MIRROR_R2_")
assert "github.ref == 'refs/heads/main'" in publish_workflow
assert "--base" not in publish_workflow
for key in ("ACCOUNT_ID", "BUCKET", "ACCESS_KEY_ID", "SECRET_ACCESS_KEY"):
    assert "secrets.OMA_MIRROR_R2_" + key in publish_workflow
print("artifact: disk gates, verified link/rename/copy, bounded fetch retries, byte parity, default R2 transport, dry-run, closed-set/hash/size/tip checks, multipart, chain ordering, provenance, workflow gates, concurrent advance, stale/watermark guards, CAS retries and ambiguous failures passed")
