"""Publish or conditionally remove local leases. Run from the repository root."""
import os
import sys


def update(problem, lease, save):
    if not problem or problem in (".", "..") or os.path.basename(problem) != problem:
        raise ValueError("invalid problem id")
    if not lease or lease == b"none":
        if save:
            raise ValueError("missing lease")
        return

    path = os.path.join(".oma", "leases", problem)
    # Lock a stable file outside the active lease list. Never unlink the lock:
    # waiters must all use the same inode, even across a replacement or crash.
    locks = ".oma/lease-locks"
    os.makedirs(locks, exist_ok=True)
    with open(os.path.join(locks, problem), "a+b") as lock:
        if os.name == "nt":
            import msvcrt
            lock.seek(0)
            msvcrt.locking(lock.fileno(), msvcrt.LK_LOCK, 1)
        else:
            import fcntl
            fcntl.flock(lock, fcntl.LOCK_EX)

        if save:
            # Readers need no lock: they see the entire old or new token.
            import tempfile
            tmp = tempfile.NamedTemporaryFile(dir=".oma", delete=False)
            try:
                with tmp:
                    tmp.write(lease + b"\n")
                os.replace(tmp.name, path)
            except BaseException:
                os.unlink(tmp.name)
                raise
        else:
            try:
                with open(path, "rb") as f:
                    current = f.read().rstrip(b"\r\n")
                if current == lease:
                    os.unlink(path)
            except FileNotFoundError:
                pass


if __name__ == "__main__":
    if sys.argv[1] == "batch":
        failed = False
        for row in sys.stdin.buffer:
            problem, lease = row.rstrip(b"\r\n").split(b"\t", 1)
            try:
                update(os.fsdecode(problem), lease, False)
            except (OSError, ValueError):
                failed = True
        sys.exit(int(failed))
    elif sys.argv[1] == "save":
        import json
        reply = json.load(sys.stdin.buffer)
        problem = reply["problem"]["id"]
        if "\n" in problem or "\r" in problem:
            sys.exit("invalid problem id")
        update(problem, reply["lease"].encode(), True)
        print(problem, end="")
    elif sys.argv[1] == "clear":
        update(sys.argv[2], sys.stdin.buffer.read(), False)
    else:
        sys.exit("expected save, clear or batch")
