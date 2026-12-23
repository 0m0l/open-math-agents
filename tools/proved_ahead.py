#!/usr/bin/env python3
"""The last already-proved question before a push to main (tools/git_merge.sh proved_ahead).

A review asks it in tools/lint.py on a main that can be 15 minutes old. A target can be proved in between, and its step
proof or reduction then lands for nothing. Asked here again, on the exact main the commit is built on.

usage: proved_ahead.py <data/twins.json> <requests> < names
requests: one "<id>\\t<file>\\t<new|replace>\\t<pull request>" per line, in the order they are added. names: `git ls-tree --name-only -z
<main> proofs/`. For each new file whose target, an ancestor of it or a twin is proved on that main, or by an earlier file
of the same requests whose pull request is older too (a newer one that asked first takes nothing from an older one): "<id>\\t<what is proved>". Exit 0 when every request was answered; anything else is no answer.
The rule is lint.py's already_proved_issues (tests/test_proved_ahead.py compares the two)."""
import json
import re
import sys

STEP = re.compile(r"^(.+)\.R(\d{1,2})\.H([1-4])$")


def asks(path, twin):
    """What would make a new file add nothing, nearest first."""
    m = re.fullmatch(r"(proofs|reductions)/([A-Za-z0-9_.'\-]+)\.lean", path)
    if not m:
        return []
    folder, stem = m.groups()
    if folder == "reductions":
        up = re.fullmatch(r"(.+)\.R\d{1,2}", stem)
        chain = [up[1]] if up else []
    else:
        up = STEP.fullmatch(stem)
        chain = [up[1]] if up else []
        if not up:
            return [twin[stem]] if stem in twin else []
    while chain and (up := STEP.fullmatch(chain[-1])):
        chain.append(up[1])
    return chain + [twin[t] for t in chain if t in twin]


def main(argv):
    twin = {}
    for a, b in json.load(open(argv[1], encoding="utf-8"))["pairs"]:
        twin[a], twin[b] = b, a
    proved = {n for n in sys.stdin.buffer.read().decode("utf-8", "replace").split("\0") if n}
    if not proved or not all(n.startswith("proofs/") for n in proved):
        raise ValueError("no list of main's proofs")   # (an empty answer is a failed read, never "nothing is proved")
    out, added = [], {}   # {file added by these requests: its pull request}
    for line in open(argv[2], encoding="utf-8"):
        rid, path, mode, number = line.rstrip("\n").split("\t")
        number = int(number)
        hit = None
        if mode == "new" and path not in proved and path not in added:
            hit = next((t for t in asks(path, twin) if (name := f"proofs/{t}.lean") in proved or added.get(name, number) < number), None)
        if hit is None:
            added[path] = min(number, added.get(path, number))
        else:
            out.append(f"{rid}\t{hit}\n")
    sys.stdout.write("".join(out))


if __name__ == "__main__":
    main(sys.argv)
