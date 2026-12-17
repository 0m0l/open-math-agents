"""Private, byte-exact inputs and recovery copies for local proof checks."""
import fcntl
import hashlib
import json
import os
import re
import secrets
import stat
import sys
from contextlib import contextmanager

# Match the absolute ceiling in lint.py. The checker still applies per-proof limits.
MAX_BYTES = 4096 * 1024


@contextmanager
def directory(name, parent=None, create=False):
    if create:
        try:
            os.mkdir(name, 0o700, dir_fd=parent)
        except FileExistsError:
            pass
    fd = os.open(name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=parent)
    try:
        if create and os.fstat(fd).st_mode & 0o077:
            raise ValueError("archive directory is not private")
        yield fd
    finally:
        os.close(fd)


def read(parent, name, private=False):
    fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode) or (private and (info.st_mode & 0o077 or info.st_nlink != 1)):
            raise ValueError("unsafe file")
        data = stream.read(MAX_BYTES + 1)
        if len(data) > MAX_BYTES:
            raise ValueError("file larger than 4096 KiB")
        return data


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def write(parent, name, data):
    fd = os.open(name, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o400, dir_fd=parent)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(data)
    except BaseException:
        os.unlink(name, dir_fd=parent)
        raise


def archive(folder, oid, data):
    # Link a completed file without replacing a concurrent writer or following a link.
    fcntl.flock(folder, fcntl.LOCK_EX)
    try:
        existing = read(folder, oid, private=True)
    except FileNotFoundError:
        pass
    else:
        if existing != data:
            raise ValueError("existing accepted copy is corrupt")
        return
    tmp = ".tmp-" + secrets.token_hex(12)
    write(folder, tmp, data)
    try:
        os.link(tmp, oid, src_dir_fd=folder, dst_dir_fd=folder, follow_symlinks=False)
    finally:
        os.unlink(tmp, dir_fd=folder)


def main(action, path, work, expected=None):
    if not re.fullmatch(r"proofs/[A-Za-z0-9_.'-]+\.lean", path):
        raise ValueError("invalid proof path")
    name = path.split("/")[1]
    with directory(work) as out:
        if action == "capture":
            with directory("proofs") as src:
                data = read(src, name)
            os.mkdir("proofs", 0o700, dir_fd=out)
            with directory("proofs", out) as dst:
                write(dst, name, data)
            print(blob(data))
            return
        verdict = json.loads(read(out, "verdict.json"))
        if (action != "publish" or not isinstance(verdict, dict) or verdict.get("file") != path
                or verdict.get("verdict") != "accepted" or verdict.get("ok") is not True
                or verdict.get("type") not in ("proof", "step")):
            raise ValueError("no matching accepted verdict")
        with directory("proofs", out) as src:
            data = read(src, name, private=True)
        if blob(data) != expected:
            raise ValueError("checked snapshot changed")
    with directory(".oma") as state, directory("accepted", state, True) as base, directory(name, base, True) as folder:
        archive(folder, expected, data)


if __name__ == "__main__":
    try:
        main(*sys.argv[1:])
    except (OSError, ValueError, NotImplementedError, AttributeError) as error:
        sys.exit(f"oma: {error}")
