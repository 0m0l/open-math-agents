#!/usr/bin/env python3
"""Select the physics problems the maintainers add to the catalogue, and copy them byte for byte into
content/physics/problems/ (maintainer tool, run locally; the catalogue is curated by the maintainers, like mathematics).

    python3 -I tools/physics_curate.py <finder folder> [--dest content/physics/problems] [--dry-run]

The finder folder holds the output of the maintainers' finders and verifiers. Three sources, in this order:

  topropose/<id>.json      problems already approved by the maintainers: always selected.
  candidates/<id>.json     problems found by the maintainers' agents: selected only when the LATEST row for <id> is
                           APPROVE in BOTH verifier_verdicts.tsv and verifier2_verdicts.tsv (columns: id, verdict, ...).
  community/pr<N>-<id>.json  problems proposed by community members in pull request #N: selected only when BOTH
                           verifiers of its half say APPROVE in their latest row for #N: community/V1.tsv and V2.tsv
                           (first half), or community/V3.tsv and V4.tsv (second half); columns: pr, proposer, id,
                           verdict, reason, evidence. The file keeps its own "proposer" (the credit).

Every table is tab-separated with a header row; a later row replaces an earlier one for the same key (no CSV quoting:
the reasons contain quotes). A selected file must pass tools/physics_check.py, use a contract the catalogue accepts
(lean or certified: a Lean proof or a certified computation) and not repeat an id or a title already selected; an id
in an earlier source wins. Files are copied unchanged. Files already in the destination that the rule does not select
are reported, never deleted: removing a problem is a maintainer's decision. Exit status 0 when nothing was invalid.
"""
import argparse
import json
import os
import re
import shutil
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import physics_check  # noqa: E402

FINDER_VERDICTS = ("verifier_verdicts.tsv", "verifier2_verdicts.tsv")
COMMUNITY_HALVES = (("V1.tsv", "V2.tsv"), ("V3.tsv", "V4.tsv"))
ACCEPTED_CONTRACTS = ("lean", "certified")
COMMUNITY_FILE = re.compile(r"pr(\d+)-([a-z0-9][a-z0-9-]{4,70})\.json")


def latest(path, key_col, verdict_col):
    """{key: verdict} from a verdict table, the last row of each key winning; {} when the file does not exist."""
    out = {}
    if not os.path.isfile(path):
        return out
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f):
            cols = line.rstrip("\n").split("\t")
            if n == 0 or len(cols) <= max(key_col, verdict_col) or not cols[key_col].strip():
                continue
            out[cols[key_col].strip()] = cols[verdict_col].strip().upper()
    return out


def json_files(d):
    return sorted(f for f in os.listdir(d) if f.endswith(".json")) if os.path.isdir(d) else []


def candidates(src):
    """[(id, path, origin)] in priority order, and {label: reason} for what the verdicts leave out."""
    out, skipped = [], {}
    for f in json_files(os.path.join(src, "topropose")):
        out.append((f[:-5], os.path.join(src, "topropose", f), "topropose"))
    tables = [latest(os.path.join(src, t), 0, 1) for t in FINDER_VERDICTS]
    for f in json_files(os.path.join(src, "candidates")):
        pid = f[:-5]
        verdicts = [t.get(pid) for t in tables]
        if all(v == "APPROVE" for v in verdicts):
            out.append((pid, os.path.join(src, "candidates", f), "candidates"))
        else:
            skipped[pid] = "verdicts " + " / ".join(v or "none" for v in verdicts)
    cdir = os.path.join(src, "community")
    halves = [[latest(os.path.join(cdir, t), 0, 3) for t in pair] for pair in COMMUNITY_HALVES]
    for f in json_files(cdir):
        m = COMMUNITY_FILE.fullmatch(f)
        if not m:
            continue
        pr, pid = m.group(1), m.group(2)
        verdict_pairs = [[t.get(pr) for t in half] for half in halves]
        if any(all(v == "APPROVE" for v in pair) for pair in verdict_pairs):
            out.append((pid, os.path.join(cdir, f), f"community #{pr}"))
        else:
            seen = [pair for pair in verdict_pairs if any(pair)]
            skipped[f"#{pr} {pid}"] = "verdicts " + (" / ".join(v or "none" for v in seen[0]) if seen else "none yet")
    return out, skipped


def select(src):
    """[(id, path, origin)] to copy, sorted by id; {label: reason} left out; [(label, reason)] invalid."""
    chosen, titles, invalid = {}, {}, []
    found, skipped = candidates(src)
    for pid, path, origin in found:
        label = f"{pid} ({origin})"
        if pid in chosen:
            if chosen[pid][1] != "topropose" or origin != "candidates":
                skipped[label] = f"id already selected from {chosen[pid][1]}"
            continue
        try:
            obj = json.load(open(path, encoding="utf-8"))
            errs = physics_check.check(obj, f"{pid}.json")
        except Exception as e:  # noqa: BLE001
            obj, errs = None, [f"unreadable: {e}"]
        if errs:
            invalid.append((label, "; ".join(errs)))
            continue
        if obj["verify"] not in ACCEPTED_CONTRACTS:
            skipped[label] = f"contract {obj['verify']}: the catalogue takes {' and '.join(ACCEPTED_CONTRACTS)} only"
            continue
        key = physics_check.norm_title(obj["title"])
        if key and key in titles:
            skipped[label] = f"same title as {titles[key]}"
            continue
        if key:
            titles[key] = pid
        chosen[pid] = (path, origin)
    return sorted((pid, p, o) for pid, (p, o) in chosen.items()), skipped, invalid


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.strip().splitlines()[0])
    ap.add_argument("src")
    ap.add_argument("--dest", default=physics_check.DIR)
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args(argv)
    chosen, skipped, invalid = select(a.src)
    for pid, path, origin in chosen:
        print(f"select   {pid}  ({origin})")
        if not a.dry_run:
            os.makedirs(a.dest, exist_ok=True)
            shutil.copyfile(path, os.path.join(a.dest, f"{pid}.json"))
    for label, why in sorted(skipped.items()):
        print(f"skip     {label}: {why}")
    for label, why in invalid:
        print(f"INVALID  {label}: {why}")
    ids = {pid for pid, _, _ in chosen}
    for f in json_files(a.dest):
        if f[:-5] not in ids:
            print(f"keep     {f[:-5]}  (in the catalogue, not selected by the rule: remove it by hand if it should go)")
    print(f"{len(chosen)} selected" + (" (dry run, nothing copied)" if a.dry_run else f", copied to {os.path.normpath(a.dest)}"))
    return 1 if invalid else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
