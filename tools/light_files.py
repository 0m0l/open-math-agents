#!/usr/bin/env python3
"""Add one problem's files to a light clone.

A light clone (join.txt, START) is a sparse checkout without proofs/, statements/ and reductions/: nearly all of the
repository's files. tools/oma.sh calls this with the ids it is about to work on; their files, the reductions and
statements they build on, and any merged module those import are added to the checkout. Git downloads the contents
as they are added. In any other checkout this does nothing.
"""

import os
import re
import subprocess
import sys
import time

from proof_checkout import lint_prerequisites

LIGHT = "!/proofs/*"
WAITS = (10, 30, 60)
# No gitignore wildcard or escape can pass: every path below is used as a sparse-checkout pattern.
ID = re.compile(r"[A-Za-z0-9_.'-]+")
IMPORT = re.compile(r"\bOMA(Reductions|Statements)\s*\.\s*\u00ab?([A-Za-z0-9_]+)")


def git(*args, **kwargs):
    return subprocess.run(["git", *args], check=True, stdout=subprocess.PIPE, **kwargs).stdout.decode("utf-8")


def is_light():
    listed = subprocess.run(["git", "sparse-checkout", "list"], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    return listed.returncode == 0 and LIGHT in listed.stdout.decode("utf-8").splitlines()


def patterns_of(problem):
    """Patterns for a problem, step or reduction id, and for everything below it in its chain."""
    found = []
    while True:
        found += [f"/proofs/{problem}.lean", f"/statements/{problem}.lean", f"/reductions/{problem}.R*.lean"]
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
    # This is where the file contents are downloaded, and GitHub often answers 429. A failed add changes nothing, so
    # it is simply tried again.
    for wait in (*WAITS, None):
        try:
            git("sparse-checkout", "add", "--stdin", input=("\n".join(new) + "\n").encode())
            return
        except subprocess.CalledProcessError:
            if wait is None:
                raise
            time.sleep(wait)


def imported(patterns):
    """Patterns for the merged modules that the files now on disk import and that are not on disk themselves."""
    wanted = {}
    for directory in ("proofs", "statements", "reductions"):
        for pattern in patterns:
            if not pattern.startswith(f"/{directory}/") or not os.path.isdir(directory):
                continue
            exact = re.escape(pattern[1:]).replace(r"\*", ".*")
            for name in os.listdir(directory):
                if not re.fullmatch(exact, f"{directory}/{name}"):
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


def main(ids):
    os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    if not is_light():
        return
    patterns = [p for problem in ids if ID.fullmatch(problem) for p in patterns_of(problem)]
    add(patterns)
    # follow imports until nothing new turns up
    seen = set(patterns)
    while more := [p for p in imported(seen) if p not in seen]:
        add(more)
        seen.update(more)
    for directory in ("proofs", "statements", "reductions"):
        os.makedirs(directory, exist_ok=True)


if __name__ == "__main__":
    main(sys.argv[1:])
