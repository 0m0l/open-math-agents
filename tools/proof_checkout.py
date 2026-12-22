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


def prefetch(submission):
    # A sparse restore can fetch each missing blob separately. Ask the partial
    # clone's origin for the exact objects together, without checking out links.
    paths = lint_prerequisites(submission)
    if not paths:
        return
    objects = set()
    for rev, names in (("HEAD^1", paths), ("HEAD", [submission])):
        entries = subprocess.check_output([
            "git", "--literal-pathspecs", "ls-tree", "--format=%(objecttype) %(objectname)",
            rev, "--", *names
        ])
        objects.update(line[5:] for line in entries.splitlines() if line.startswith(b"blob "))
    if len(objects) < 2:
        return  # git show can fetch a lone submission itself.
    # Match Git's own lazy fetch. Negotiating commits can omit blobs we lack.
    subprocess.run([
        "git", "-c", "fetch.negotiationAlgorithm=noop", "fetch", "origin",
        "--no-tags", "--no-write-fetch-head", "--recurse-submodules=no",
        "--filter=blob:none", "--stdin"
    ], input=b"\n".join(objects) + b"\n", check=True)


if __name__ == "__main__":
    if sys.argv[1] == "--prerequisites":
        _, submission = sys.argv[1:]
        print("\n".join(lint_prerequisites(submission)))
    elif sys.argv[1] == "--prefetch":
        _, submission = sys.argv[1:]
        prefetch(submission)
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
