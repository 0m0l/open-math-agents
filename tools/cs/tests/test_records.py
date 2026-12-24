"""The 37 records against the pages they were read from.
    python3 -I tests/test_records.py <path to content/cs/problems.json>
For each record: the problem is one of the four families' 37 (LAUNCH.md), a file problem, its statement is the one the
record was read from (statement_sha256), and every number the checker uses appears in the statement."""
import hashlib
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
from harness import ROOT, COUNT, FAILS, done  # noqa: E402

IDS = """binarycode-a-25-12 binarycode-a-18-6 binarycode-a-21-10 binarycode-a-22-10 cwcode-27-8-5 cwcode-18-6-5
cwcode-23-8-6 quaternary-code-a4-6-3 ternarycode-a3-7-3 miplib-sorrell7 trifferent-codes-length-10
single-deletion-code-n12 odd-cycle-power-independence shannon-capacity-c9-lower subspace-code-a2-7-4-3 cage-3-13
cage-3-14 cage-3-15 cage-3-16 degdiam-3-5 degdiam-3-6 degdiam-3-8 degdiam-4-3 degdiam-5-3 degdiam-8-2 sortnet-size-17
sortnet-size-18 sortnet-size-24 sortnet-size-32 sortnet-depth-18 sortnet-depth-29 merging-network-open-sizes
matmul-rank-334 matmul-rank-344 matmul-rank-445 matmul-rank-555 matmul-rank-666""".split()


def note(ok, name, extra=""):
    COUNT[0] += 1
    print("%s %-44s %s" % ("ok  " if ok else "FAIL", name, extra))
    if not ok:
        FAILS.append(name)


P = {p["id"]: p for p in json.load(open(sys.argv[1], encoding="utf-8"))["problems"]}
recs = {f[:-5]: json.load(open(os.path.join(ROOT, "records", f))) for f in os.listdir(os.path.join(ROOT, "records"))}
note(set(IDS) == set(recs), "the records are exactly these problems", "%d records" % len(recs))
OFF = json.load(open(os.path.join(ROOT, "on.json")))["off"]  # judge no answer today
IDS = [i for i in IDS if i not in OFF]
for pid in IDS:
    r, p = recs.get(pid), P.get(pid)
    if r is None:
        note(False, pid, "missing record")
        continue
    if p is None:
        print("skip %-44s not in this list" % pid)
        continue
    sup = "\u2070\u00b9\u00b2\u00b3\u2074\u2075\u2076\u2077\u2078\u2079"
    sub = "\u2080\u2081\u2082\u2083\u2084\u2085\u2086\u2087\u2088\u2089"
    st = p["statement"].translate({ord(c): "^%d" % (i % 10) for i, c in enumerate(sup + sub)})
    nums = set(re.findall(r"\d+", st))
    need = set()
    if r["program"] == "words":
        for c in r.get("cells", []):
            need |= {str(c["beat"]), str(c["n"])}
            if "d" in c:
                need.add(str(c["d"]))
        if "weight" in r:
            need.add(str(r["weight"]))
        if r["test"] in ("hamming", "zchannel", "deletion1", "subspace") and len(r["cells"]) == 1:
            need.add(str(r["cells"][0]["beat"] + 1))  # the size the page asks for
        if "capacity" in r:
            need |= {str(r["capacity"]["base"]), str(r["capacity"]["root"])}
        if "q" in r and r["test"] == "cyclepower":
            need.add(str(r["q"]))
    elif r["program"] == "graphs":
        need |= {str(r["record"]), str(r["degree"])}
        need.add(str(r.get("girth", r.get("diameter"))))
        need.add(str(r["record"] - 2 if r["direction"] == "below" else r["record"] + 1))
    elif r["program"] == "networks":
        if r["test"] == "sort":
            need |= {str(w) for w in r["wires"]} | {str(r["record"]), str(r["record"] - 1)}
        else:
            for pr, c in r["pairs"].items():
                need |= set(pr.split(",")) | {str(c)}
    else:
        need |= {str(r["record"]), str(r["record"] - 1)} | {str(x) for x in r["shape"]}
    missing = sorted(need - nums, key=int)
    same = r["statement_sha256"] == hashlib.sha256(p["statement"].encode("utf-8")).hexdigest()
    note(p["check"] == "file" and same and not missing, pid,
         ("%s, beat %s %s" % (r["program"], r["direction"], r["record"])) +
         ("" if same else "; STATEMENT CHANGED since the record was read") +
         ("; not in the statement: %s" % missing if missing else ""))
done()
