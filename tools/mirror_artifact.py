#!/usr/bin/env python3
"""Offline artifact validation; deliberately no credentials or network operations."""
import datetime as dt
import errno
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys

WORKSPACE_BYTES = 24 * 1024**3
BUNDLE_BYTES = 12 * 1024**3
HEADROOM_BYTES = 16 * 1024**2


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_stream(stream, expected_sha, expected_size):
    """Bound memory and disk use while checking the complete response body."""
    digest = hashlib.sha256()
    size = 0
    while chunk := stream.read(1024**2):
        size += len(chunk)
        require(size <= expected_size, "uploaded object size mismatch")
        digest.update(chunk)
    require(size == expected_size and digest.hexdigest() == expected_sha,
            "uploaded object sha256/size mismatch")


def check_space(path, needed, *, disk_usage=None):
    """Measure the destination filesystem, including before a directory exists."""
    disk_usage = disk_usage or shutil.disk_usage
    existing = path
    while not existing.exists():
        existing = existing.parent
    free = disk_usage(existing).free
    require(free >= needed,
            f"insufficient disk space: path={path} needed={needed} free={free} bytes")


def prepare_directory(path):
    require(not path.is_symlink() and (not path.exists() or
            (path.is_dir() and not any(path.iterdir()))),
            "artifact output must be an empty directory (not a symlink)")
    check_space(path, HEADROOM_BYTES)
    path.mkdir(parents=True, exist_ok=True)


def stage_file(source, destination, sha, size):
    """Reuse bundle storage; a cross-device fallback must reserve its own bytes."""
    require(not destination.exists() and not destination.is_symlink(), "artifact destination exists")
    check_space(destination.parent, HEADROOM_BYTES)
    destination.parent.mkdir(parents=True, exist_ok=True)
    unavailable = (errno.EXDEV, errno.EPERM, errno.EACCES, errno.ENOTSUP, errno.EMLINK, errno.ENOSYS)
    try:
        try:
            os.link(source, destination)
        except OSError as exc:
            if exc.errno not in unavailable:
                raise
            try:
                # Unlike mv, rename never silently copies between filesystems.
                os.rename(source, destination)
            except OSError as exc:
                if exc.errno not in unavailable:
                    raise
                check_space(destination, size + HEADROOM_BYTES)
                with source.open("rb") as src, destination.open("xb") as dst:
                    shutil.copyfileobj(src, dst, length=1024**2)
        with destination.open("rb") as staged:
            verify_stream(staged, sha, size)
    except (OSError, ValueError):
        destination.unlink(missing_ok=True)
        raise


def workspace(candidates, *, disk_usage=shutil.disk_usage):
    # Capacity is measured at runtime; /mnt is not necessarily a separate disk.
    selected = None
    failures = []
    for candidate in candidates:
        try:
            check_space(candidate, WORKSPACE_BYTES, disk_usage=disk_usage)
        except ValueError as exc:
            failures.append(str(exc))
            print(f"mirror disk: {exc}", file=sys.stderr)
        else:
            if selected is None:
                selected = candidate
    require(selected is not None, "; ".join(failures))
    require(not any(c in str(selected) for c in "\r\n"), "invalid workspace path")
    selected.mkdir(parents=True, exist_ok=True)
    return selected


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def read_json(path):
    require(path.stat().st_size <= 16 * 1024**2, "oversize JSON")
    return json.loads(path.read_text(), object_pairs_hook=unique_object)


def timestamp(value):
    require(isinstance(value, str) and re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", value), "invalid timestamp")
    return dt.datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=dt.timezone.utc)


def hex_value(value, length):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{%d}" % length, value)


def checkpoint(directory, source, tip, fetched_at):
    """Save a header-verified base without making it a publishable artifact."""
    prepare_directory(directory)
    require(hex_value(tip, 40), "invalid unchecked tip")
    timestamp(fetched_at)
    with source.open("rb") as bundle:
        sha = hashlib.file_digest(bundle, "sha256").hexdigest()
    state = dict(status="unchecked", tip=tip, sha256=sha,
                 size=source.stat().st_size, fetched_at=fetched_at)
    # Both paths are in OMA_MIRROR_STATE. Never silently copy a multi-GB bundle.
    os.rename(source, directory / "base.bundle")
    (directory / "unchecked.json").write_text(json.dumps(state) + "\n")


def resume_checkpoint(directory):
    require(not directory.is_symlink() and directory.is_dir(), "missing unchecked state")
    require({p.name for p in directory.iterdir()} == {"base.bundle", "unchecked.json"},
            "invalid unchecked state files")
    for name in ("base.bundle", "unchecked.json"):
        require(stat.S_ISREG((directory / name).lstat().st_mode), "unchecked file must be regular")
    state = read_json(directory / "unchecked.json")
    require(isinstance(state, dict) and set(state) == {"status", "tip", "sha256", "size", "fetched_at"}
            and state["status"] == "unchecked", "invalid unchecked state")
    require(hex_value(state["tip"], 40) and hex_value(state["sha256"], 64), "invalid unchecked tip/checksum")
    require(type(state["size"]) is int and 0 < state["size"] <= 100 * 1024**3, "invalid unchecked size")
    timestamp(state["fetched_at"])
    with (directory / "base.bundle").open("rb") as bundle:
        verify_stream(bundle, state["sha256"], state["size"])
    return state


def index_base(path, repository, tip):
    """Import/check once, passing the pack's file offset directly to index-pack."""
    # bundle unbundle in Git >=2.40 does not forward transfer.fsckObjects to
    # index-pack. Fetch's bundle transport also uses unbundle. Use explicit
    # --strict: hash every object, check syntax and reject missing links.
    with path.open("rb", buffering=0) as bundle:
        require(bundle.readline(4096) in (b"# v2 git bundle\n", b"# v3 git bundle\n"), "invalid bundle header")
        refs = []
        for _ in range(4096):
            line = bundle.readline(4096)
            if line == b"\n":
                break
            require(line.endswith(b"\n") and not line.startswith(b"-"), "invalid full base header")
            if line.startswith(b"@"):
                require(line == b"@object-format=sha1\n", "unsupported base capability")
            else:
                refs.append(line)
        else:
            raise ValueError("oversize bundle header")
        require(refs == [f"{tip} refs/heads/main\n".encode()], "unchecked bundle/tip mismatch")
        # Unbuffered input leaves the descriptor exactly at PACK; no pack copy.
        result = subprocess.run(["git", "-C", str(repository), "-c", "pack.threads=0",
                                 "index-pack", "--stdin", "--strict", "--threads=0"], stdin=bundle)
        require(result.returncode == 0, "base object check failed")


def manifest(path):
    m = read_json(path)
    require(isinstance(m, dict) and set(m) == {"base", "chain", "created_at", "fetched_at", "failures"}, "invalid manifest fields")
    require(type(m["failures"]) is int and m["failures"] >= 0, "invalid failure count")
    require(timestamp(m["created_at"]) <= timestamp(m["fetched_at"]), "reversed manifest timestamps")
    require(timestamp(m["fetched_at"]) <= dt.datetime.now(dt.timezone.utc) + dt.timedelta(minutes=5), "future manifest timestamp")
    require(isinstance(m["chain"], list), "invalid chain")
    rows = []
    seen = set()
    tip = None
    for index, b in enumerate([m["base"], *m["chain"]]):
        fields = {"url", "sha256", "size", "tip"} if index == 0 else {"url", "sha256", "size", "from", "to"}
        require(isinstance(b, dict) and set(b) == fields, "invalid bundle fields")
        to = b["tip"] if index == 0 else b["to"]
        require(hex_value(to, 40) and hex_value(b["sha256"], 64), "invalid tip/checksum")
        require(type(b["size"]) is int and 0 < b["size"] <= 100 * 1024**3, "invalid bundle size")
        if index == 0:
            key = f'base/{b["sha256"]}.bundle'
        else:
            require(b["from"] == tip and to != tip, "broken chain")
            key = f'inc/{tip[:12]}-{to[:12]}.bundle'
        require(b["url"] == key and key not in seen, "invalid/duplicate relative bundle URL")
        seen.add(key)
        rows.append((tip or "-", to, b["sha256"], b["size"], key))
        tip = to
    return m, rows


def verify(directory):
    require(not directory.is_symlink() and directory.is_dir(), "artifact must be a real directory")
    require(stat.S_ISREG((directory / "manifest.json").lstat().st_mode), "manifest must be a regular file")
    m, rows = manifest(directory / "manifest.json")
    expected = {"manifest.json", *(row[4] for row in rows)}
    expected_dirs = {str(Path(key).parent) for key in expected} - {"."}
    actual, directories = set(), set()
    for parent, dirs, files in os.walk(directory, followlinks=False):
        for name in dirs + files:
            path = Path(parent) / name
            kind = path.lstat().st_mode
            key = path.relative_to(directory).as_posix()
            require(stat.S_ISREG(kind) or stat.S_ISDIR(kind), "symlink/special file in artifact")
            (directories if stat.S_ISDIR(kind) else actual).add(key)
    require(actual == expected and directories == expected_dirs, "missing or extra artifact file/directory")
    for start, to, sha, size, key in rows:
        path = directory / key
        require(path.stat().st_size == size, "bundle size mismatch")
        digest = hashlib.sha256()
        with path.open("rb") as bundle:
            while chunk := bundle.read(1024**2):
                digest.update(chunk)
        require(digest.hexdigest() == sha, "bundle sha256 mismatch")
        # Bind the manifest tip to the bundle header, including in credential-free dry runs.
        with path.open("rb") as bundle:
            require(bundle.readline(4096) in (b"# v2 git bundle\n", b"# v3 git bundle\n"), "invalid bundle header")
            refs, prerequisites = [], []
            for _ in range(4096):
                line = bundle.readline(4096)
                if line == b"\n":
                    break
                require(line.endswith(b"\n"), "invalid bundle header")
                if line.startswith(b"-"):
                    prerequisites.append(line)
                elif not line.startswith(b"@"):
                    refs.append(line)
            else:
                raise ValueError("oversize bundle header")
        require(refs == [f"{to} refs/heads/main\n".encode()], "bundle/manifest tip mismatch")
        require(start != "-" or not prerequisites, "base bundle has prerequisites")
    return m, rows


def verify_run(run, workflow, repository, run_id):
    require(re.fullmatch(r"[1-9][0-9]*", run_id), "invalid run_id")
    require(workflow.get("path") == ".github/workflows/mirror-base.yml", "wrong workflow")
    require(type(workflow.get("id")) is int and run.get("workflow_id") == workflow["id"], "wrong workflow identity")
    require(type(run.get("id")) is int and run["id"] == int(run_id), "wrong run identity")
    require(run.get("path") == workflow["path"], "wrong run workflow path")
    repo, head = run.get("repository") or {}, run.get("head_repository") or {}
    require(repo.get("full_name") == head.get("full_name") == repository, "foreign repository")
    require(type(repo.get("id")) is int and repo["id"] == head.get("id"), "foreign head repository")
    require(run.get("head_branch") == "main" and run.get("event") in ("workflow_dispatch", "schedule"), "run is not a main base build")
    require(run.get("status") == "completed" and run.get("conclusion") == "success", "run did not succeed")
    require(hex_value(run.get("head_sha"), 40), "invalid run head")


def main(args):
    command, *args = args
    if command == "hash-stream":
        sha, size = args
        require(hex_value(sha, 64), "invalid checksum")
        verify_stream(sys.stdin.buffer, sha, int(size))
    elif command == "workspace":
        require(len(args) == 2, "expected /mnt and root-filesystem workspace candidates")
        print(f"root={workspace([Path(p) for p in args])}")
    elif command == "directory":
        prepare_directory(Path(args[0]))
    elif command == "space":
        path, needed = args
        needed = {"bundle": BUNDLE_BYTES, "manifest": HEADROOM_BYTES}.get(needed, needed)
        check_space(Path(path), int(needed))
    elif command == "stage":
        source, destination, sha, size = args
        stage_file(Path(source), Path(destination), sha, int(size))
    elif command == "checkpoint":
        directory, source, tip, fetched_at = args
        checkpoint(Path(directory), Path(source), tip, fetched_at)
    elif command == "resume":
        state = resume_checkpoint(Path(args[0]))
        print(state["tip"], state["sha256"], state["size"], state["fetched_at"])
    elif command == "index-base":
        path, repository, tip = args
        index_base(Path(path), Path(repository), tip)
    elif command == "verify-run":
        run, workflow, repository, run_id = args
        verify_run(read_json(Path(run)), read_json(Path(workflow)), repository, run_id)
    elif command == "advance":
        candidate, _ = manifest(Path(args[0]))
        current, _ = manifest(Path(args[1]))
        for field in ("created_at", "fetched_at"):
            require(timestamp(candidate[field]) >= timestamp(current[field]), "refusing an older manifest timestamp")
    elif command in ("manifest", "verify", "dry-run"):
        require(len(args) == 1, "expected one artifact directory or manifest")
        m, rows = manifest(Path(args[0])) if command == "manifest" else verify(Path(args[0]))
        for row in rows:
            if command == "dry-run":
                print(f"Would upload {row[4]} ({row[3]} bytes, sha256 {row[2]})")
            else:
                print(*row)
        if command == "dry-run":
            print("Would conditionally upload manifest.json LAST (unchanged bytes)")
            print("Offline only: R2 ancestry, timestamp and ETag checks run at publication.")
    else:
        raise ValueError("unknown artifact command")


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (ValueError, TypeError, KeyError, OSError) as exc:
        sys.exit(f"mirror artifact: {exc}")
