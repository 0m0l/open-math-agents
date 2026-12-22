#!/usr/bin/env python3
"""Materialize lint prerequisites from the individual check's exact merge."""

import os
from pathlib import Path
import re
import subprocess
import sys


def restore(paths, revision):
    if not paths:
        return
    command = ["git", "--literal-pathspecs"]
    listed = subprocess.check_output(
        command + ["ls-tree", "-z", "--name-only", revision, "--", *paths]
    )
    present = [name for name in listed.decode("ascii").split("\0") if name]
    if present:
        subprocess.run(command + [
            "restore", "--ignore-skip-worktree-bits", f"--source={revision}",
            "--worktree", "--", *present
        ], check=True)


def lint_prerequisites(submission):
    match = re.fullmatch(r"(proofs|reductions|statements)/([A-Za-z0-9_.'-]+)\.lean", submission)
    if not match:
        raise ValueError(f"invalid submission path: {submission}")
    kind, target = match.groups()
    if kind == "statements":
        return [f"content/proposals/{target}.json"]
    if kind == "reductions":
        reduction = re.fullmatch(r"(.+)\.R[0-9]{1,2}", target)
        if not reduction:
            return []  # The linter will reject the filename.
        target = reduction[1]
    paths = [f"statements/{target}.lean"]
    while step := re.fullmatch(r"(.+)\.(R[0-9]{1,2})\.H[1-4]", target):
        target, reduction = step.groups()
        paths.extend((f"reductions/{target}.{reduction}.lean", f"statements/{target}.lean"))
    paths.append(f"content/proposals/{target}.json")
    return paths


if __name__ == "__main__":
    if sys.argv[1] == "--prerequisites":
        _, submission = sys.argv[1:]
        print("\n".join(lint_prerequisites(submission)))
    elif sys.argv[1] == "--merge":
        _, submission = sys.argv[1:]
        paths = lint_prerequisites(submission)
        # A partial clone can fetch one blob per path even in a single restore.
        # check-proof verified no other changes, so HEAD also names the base inputs.
        if subprocess.run(["git", "config", "--bool", "remote.origin.promisor"],
                          stdout=subprocess.PIPE).stdout.strip() == b"true":
            listing = subprocess.check_output(["git", "ls-tree", "HEAD", "--", submission, *paths])
            blobs = [row.split()[2] for row in listing.splitlines() if row.split()[1] == b"blob"]
            if len(blobs) > 1:
                subprocess.run(["git", "-c", "fetch.negotiationAlgorithm=noop", "fetch", "origin",
                                "--no-tags", "--no-write-fetch-head", "--recurse-submodules=no",
                                "--filter=blob:none", "--stdin"], input=b"\n".join(blobs) + b"\n", check=True)
        restore(paths, "HEAD^1")
        # Never check out a submitted symlink. Always use raw bytes, even with filters.
        target = Path(submission)
        target.parent.mkdir(exist_ok=True)
        target.unlink(missing_ok=True)
        with target.open("xb") as out:
            subprocess.run(["git", "show", f"HEAD:{submission}"], stdout=out, check=True)
    elif sys.argv[1] == "--full":
        _, submission = sys.argv[1:]
        # The caller may be in the Formal Conjectures project.
        os.chdir(Path(__file__).resolve().parents[1])
        submitted = Path(submission)
        blob = submitted.read_bytes()
        restore(["reductions", "statements"], "HEAD")
        submitted.unlink()
        submitted.write_bytes(blob)
    else:
        submission, = sys.argv[1:]
        restore(lint_prerequisites(submission), "HEAD^1")
