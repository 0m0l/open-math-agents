#!/usr/bin/env python3
"""Tests of tools/physics_curate.py (the maintainers' selection of physics problems): the two-verifier rule for the
finders' candidates and for community proposals, latest row wins, accepted contracts, duplicates, byte-for-byte copy.
Every problem here is a clearly marked EXAMPLE. Run: python3 -I tests/test_physics_curate.py"""
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "tools"))
import physics_curate as cur  # noqa: E402

FAIL = 0


def ok(cond, name):
    global FAIL
    print(("ok   " if cond else "FAIL ") + name)
    FAIL += not cond


fx = json.load(open(os.path.join(HERE, "physics_fixtures.json"), encoding="utf-8"))
base = next(c["obj"] for c in fx["cases"] if c["name"] == "valid review proposal")


def problem(pid, verify="certified", title=None):
    o = dict(base, id=pid, verify=verify, title=title or f"EXAMPLE ONLY: curation fixture {pid}")
    if verify in ("certified", "reproducible"):
        o["quantity"] = "EXAMPLE ONLY: placeholder quantity"
    else:
        o.pop("quantity", None)
    return o


with tempfile.TemporaryDirectory() as d:
    for sub in ("topropose", "candidates", "community"):
        os.makedirs(os.path.join(d, sub))

    def put(sub, name, obj, raw=None):
        with open(os.path.join(d, sub, name), "w", encoding="utf-8") as f:
            f.write(raw if raw is not None else json.dumps(obj, indent=1) + "\n")

    put("topropose", "example-top-one.json", problem("example-top-one"), raw=json.dumps(problem("example-top-one")) + "   \n")
    put("candidates", "example-top-one.json", problem("example-top-one", title="EXAMPLE ONLY: another version"))
    put("candidates", "example-cand-yes.json", problem("example-cand-yes", verify="lean"))
    put("candidates", "example-cand-later-no.json", problem("example-cand-later-no"))
    put("candidates", "example-cand-one-only.json", problem("example-cand-one-only"))
    put("candidates", "example-cand-review.json", problem("example-cand-review", verify="review"))
    with open(os.path.join(d, "verifier_verdicts.tsv"), "w") as f:
        f.write("id\tverdict\treason\tevidence\n"
                "example-cand-yes\tFIX\t\"quoted\" reason\t\n"
                "example-cand-yes\tAPPROVE\tok\t\n"
                "example-cand-later-no\tAPPROVE\tok\t\n"
                "example-cand-later-no\tREJECT\tno\t\n"
                "example-cand-one-only\tAPPROVE\tok\t\n"
                "example-cand-review\tAPPROVE\tok\t\n")
    with open(os.path.join(d, "verifier2_verdicts.tsv"), "w") as f:
        f.write("id\tverdict\treason\treplacement\tsources\n"
                "example-cand-yes\tAPPROVE\tok\t\t\n"
                "example-cand-later-no\tAPPROVE\tok\t\t\n"
                "example-cand-review\tAPPROVE\tok\t\t\n")
    # community: #101 approved by both verifiers of half 1, #102 by one of half 2 only, #103 a duplicate title
    put("community", "pr101-example-comm-yes.json", dict(problem("example-comm-yes"), proposer="community-person"))
    put("community", "pr102-example-comm-half.json", problem("example-comm-half"))
    put("community", "pr103-example-comm-dup.json", problem("example-comm-dup", title="EXAMPLE ONLY: curation fixture example-cand-yes"))
    head = "pr\tproposer\tid\tverdict\treason\tevidence\n"
    open(os.path.join(d, "community", "V1.tsv"), "w").write(head + "101\tcommunity-person\texample-comm-yes\tAPPROVE\tok\t\n103\tx\texample-comm-dup\tAPPROVE\tok\t\n")
    open(os.path.join(d, "community", "V2.tsv"), "w").write(head + "101\tcommunity-person\texample-comm-yes\tFIX\tfix\t\n101\tcommunity-person\texample-comm-yes\tAPPROVE\tok\t\n103\tx\texample-comm-dup\tAPPROVE\tok\t\n")
    open(os.path.join(d, "community", "V3.tsv"), "w").write(head + "102\tx\texample-comm-half\tAPPROVE\tok\t\n")

    chosen, skipped, invalid = cur.select(d)
    ids = [pid for pid, _, _ in chosen]
    ok(ids == ["example-cand-yes", "example-comm-yes", "example-top-one"], f"selection: {ids}")
    ok(dict((pid, o) for pid, _, o in chosen)["example-top-one"] == "topropose", "topropose wins over candidates for the same id")
    ok("example-cand-later-no" in skipped and "REJECT" in skipped["example-cand-later-no"], "the latest verdict row wins")
    ok("example-cand-one-only" in skipped, "one verifier is not enough")
    ok(any("example-cand-review" in k and "contract review" in v for k, v in skipped.items()), "only lean and certified contracts are accepted")
    ok(any("#102" in k for k in skipped), "a community file needs both verifiers of its half")
    ok(any("example-comm-dup" in k and "same title" in v for k, v in skipped.items()), "a duplicate title is left out")
    ok(invalid == [], "no invalid file")

    dest = os.path.join(d, "dest")
    r = subprocess.run([sys.executable, "-I", os.path.join(HERE, "..", "tools", "physics_curate.py"), d, "--dest", dest], capture_output=True, text=True)
    ok(r.returncode == 0, "CLI exits 0")
    ok(sorted(os.listdir(dest)) == [f"{i}.json" for i in ids], "CLI copies the selected files")
    ok(open(os.path.join(dest, "example-top-one.json"), "rb").read() == open(os.path.join(d, "topropose", "example-top-one.json"), "rb").read(),
       "files are copied byte for byte")
    ok(json.load(open(os.path.join(dest, "example-comm-yes.json")))["proposer"] == "community-person", "a community file keeps its proposer")
    r = subprocess.run([sys.executable, "-I", os.path.join(HERE, "..", "tools", "physics_curate.py"), d, "--dest", os.path.join(d, "dry"), "--dry-run"], capture_output=True, text=True)
    ok(r.returncode == 0 and not os.path.exists(os.path.join(d, "dry")), "--dry-run copies nothing")

print(f"\n{'all passed' if not FAIL else f'{FAIL} failed'} ({FAIL} failures)")
sys.exit(1 if FAIL else 0)
