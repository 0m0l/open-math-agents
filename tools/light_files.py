#!/usr/bin/env python3
"""Add one problem's files to a light clone.

A light clone (join.txt, START) is a sparse checkout without proofs/, statements/ and reductions/: nearly all of the
repository's files. tools/oma.sh calls this with the ids it is about to work on; their files, the reductions and
statements they build on, and any merged module those import are added to the checkout. Git downloads the contents
as they are added. In any other checkout this does nothing.
"""

import fnmatch
import os
import re
import subprocess
import sys

from proof_checkout import lint_prerequisites

EXCLUSIONS = {"!/proofs/*", "!/reductions/*", "!/statements/*"}
UPSTREAM = "https://github.com/lefttosolve2/open-math-agents"
LOCKS = []
# No gitignore wildcard or escape can pass: every path below is used as a sparse-checkout pattern.
ID = re.compile(r"[A-Za-z0-9_.'-]+")
IMPORT = re.compile(r"\bOMA(Reductions|Statements)\s*\.\s*\u00ab?([A-Za-z0-9_]+)")


def git(*args, **kwargs):
    return subprocess.run(["git", *args], check=True, stdout=subprocess.PIPE, **kwargs).stdout.decode("utf-8")


def is_light():
    listed = subprocess.run(["git", "sparse-checkout", "list"], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    return listed.returncode == 0 and EXCLUSIONS.issubset(listed.stdout.decode("utf-8").splitlines())


def setup():
    """Configure the two upstream URLs used by pull and the client, once per new light clone."""
    if not is_light():
        sys.exit("Set the sparse checkout as shown in join.txt before light setup.")
    # Pulling across a merge may need an old tree absent from the fork. Fetch new trees
    # up front so checking a path on main does not need another round trip.
    for suffix in ("", ".git"):
        remote = "remote." + UPSTREAM + suffix
        git("config", remote + ".skipDefaultUpdate", "true")
        git("config", remote + ".partialclonefilter", "blob:none")
        git("config", remote + ".promisor", "true")
    # Find the common base with an unsynced fork before packing, without walking every old tree.
    git("config", "push.negotiate", "true")
    git("config", "--worktree", "oma.lightClone", "true")


def patterns_of(problem):
    """Patterns for a problem, step or reduction id, and for everything below it in its chain."""
    # Its own reductions ("reduce" numbers the next one from them), not theirs: under one root there can be thousands.
    found = [f"/reductions/{problem}.R{n}.lean" for n in ("[0-9]", "[0-9][0-9]")]
    while True:
        found += [f"/proofs/{problem}.lean", f"/statements/{problem}.lean"]
        if re.fullmatch(r".+\.R[0-9]{1,2}", problem):
            found.append(f"/reductions/{problem}.lean")
            found += ["/" + path for path in lint_prerequisites(f"reductions/{problem}.lean")
                      if path.startswith(("statements/", "reductions/"))]
        parent = re.fullmatch(r"(.+)\.(?:H[1-4]|R[0-9]{1,2})", problem)
        if not parent:
            return found
        problem = parent[1]


def add(patterns):
    have = set(git("sparse-checkout", "list").splitlines())
    new = [p for p in dict.fromkeys(patterns) if p not in have]
    if not new:
        return
    # Lazy checkout tries the fork and both upstream aliases even after a 429. Ask
    # upstream once for only the missing blobs. oma.sh git_net handles refusals.
    paths = ("--\n" + "\n".join(p[1:] for p in new) + "\n").encode()
    objects = git("rev-list", "--objects", "--missing=print", "--no-object-names", "HEAD^{tree}",
                  "--stdin", input=paths)
    missing = [line[1:] for line in objects.splitlines() if line.startswith("?")]
    if missing:
        git("-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q", "--no-tags", "--no-write-fetch-head",
            "--recurse-submodules=no", "--filter=blob:none", "--stdin", UPSTREAM + ".git",
            input=("\n".join(missing) + "\n").encode())
    git("sparse-checkout", "add", "--stdin", input=("\n".join(new) + "\n").encode())


def imported(patterns):
    """Patterns for the merged modules that the files now on disk import and that are not on disk themselves."""
    wanted = {}
    for directory in ("proofs", "statements", "reductions"):
        if not os.path.isdir(directory):
            continue
        names = os.listdir(directory)
        for pattern in patterns:
            if not pattern.startswith(f"/{directory}/"):
                continue
            for name in names:
                if not fnmatch.fnmatchcase(f"{directory}/{name}", pattern[1:]):
                    continue
                with open(f"{directory}/{name}", encoding="utf-8", errors="replace") as source:
                    for library, module in IMPORT.findall(source.read()):
                        wanted.setdefault(library.lower(), set()).add(module)
    found = []
    for directory, modules in wanted.items():
        # Module names replace every other character with "_" (tools/check.sh), so compare in that form.
        for path in git("ls-tree", "--name-only", "HEAD", "--", directory + "/").splitlines():
            stem = path[len(directory) + 1:-len(".lean")]
            prefix = "R_" if directory == "reductions" else "S_"
            if path.endswith(".lean") and ID.fullmatch(stem) and prefix + re.sub(r"[^A-Za-z0-9]", "_", stem) in modules:
                found.append("/" + path)
    return found


def lock():
    """One run at a time: two concurrent "sparse-checkout add" can each drop the other's files. Held until exit."""
    try:
        import fcntl
    except ImportError:  # not a POSIX Python
        return
    held = open(git("rev-parse", "--git-path", "light-files.lock").strip(), "w")
    fcntl.flock(held, fcntl.LOCK_EX)
    LOCKS.append(held)


def main(ids):
    os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    if ids == ["--setup"]:
        return setup()
    if not is_light():
        # A missing pattern file must not make reduce reuse an existing reduction number.
        if subprocess.run(["git", "config", "--bool", "core.sparseCheckout"], stdout=subprocess.PIPE).stdout.strip() == b"true":
            sys.exit("Light checkout patterns missing. Restore the sparse-checkout rules from join.txt before retrying.")
        return
    patterns = [p for problem in ids if ID.fullmatch(problem) for p in patterns_of(problem)]
    lock()
    add(patterns)
    # follow imports until nothing new turns up
    seen = set(patterns)
    while more := [p for p in imported(seen) if p not in seen]:
        add(more)
        seen.update(more)
    for directory in ("proofs", "statements", "reductions"):
        os.makedirs(directory, exist_ok=True)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)  # Git has already printed the cause.
