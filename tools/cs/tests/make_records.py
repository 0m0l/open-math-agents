"""Writes records/<id>.json from the values in each page's own statement.
    python3 -I tools/cs/tests/make_records.py content/cs/problems.json tools/cs
statement_sha256 pins the statement text the record was read from: if the page changes, read the new statement against
the values below, then run this again (until then tools/cs_check.py holds the answers of that problem for a person)."""
import hashlib
import json
import os
import sys

OFF = json.load(open(os.path.join(os.path.dirname(os.path.realpath(__file__)), "../on.json")))["off"]
UPPER = "the upper-bound side (a proof that no larger object exists, with an exact certificate) is not checked here"
LOWER = "the lower-bound side (a proof of optimality) is not checked here"


def L(max_bytes=1 << 20, cpu=60, mem=512, **kw):
    d = {"max_bytes": max_bytes, "cpu_seconds": cpu, "memory_mb": mem}
    d.update(kw)
    return d


def hamming(n, d, beat, q=2, weight=None, max_words=2000):
    r = {"program": "words", "test": "hamming", "q": q, "cells": [{"n": n, "d": d, "beat": beat}],
         "measure": "number of words", "direction": "above", "record": beat, "max_words": max_words,
         "limits": L(), "not_checked": UPPER}
    if weight is not None:
        r["weight"] = weight
    return r


R = {}
R["binarycode-a-25-12"] = hamming(25, 12, 52)
R["binarycode-a-18-6"] = hamming(18, 6, 512)
R["binarycode-a-21-10"] = hamming(21, 10, 42)
R["binarycode-a-22-10"] = hamming(22, 10, 64)
R["cwcode-27-8-5"] = hamming(27, 8, 31, weight=5)
R["cwcode-18-6-5"] = hamming(18, 6, 69, weight=5)
R["cwcode-23-8-6"] = hamming(23, 8, 77, weight=6)
R["quaternary-code-a4-6-3"] = dict(hamming(6, 3, 164, q=4), cells=[
    {"n": 6, "d": 3, "beat": 164}, {"n": 7, "d": 3, "beat": 512}, {"n": 7, "d": 4, "beat": 128},
    {"n": 8, "d": 4, "beat": 352}, {"n": 8, "d": 5, "beat": 76}],
    not_checked="the other cells of Brouwer's table (n <= 12) that the page's 'counts' line also admits, and every "
                "upper bound; only the five cells named in the statement are checked")
R["ternarycode-a3-7-3"] = hamming(7, 3, 99, q=3)
R["miplib-sorrell7"] = {"program": "words", "test": "zchannel", "cells": [{"n": 11, "beat": 198}],
                        "measure": "number of words", "direction": "above", "record": 198, "max_words": 2048,
                        "limits": L(), "not_checked": UPPER}
R["trifferent-codes-length-10"] = {
    "program": "words", "test": "trifferent",
    "cells": [{"n": 10, "beat": 31}],
    "measure": "number of words", "direction": "above", "record": 31, "max_words": 400, "limits": L(cpu=60),
    "not_checked": "a proof that T(10) = 31; every length other than 10; codes of more than 400 words (time)"}
R["single-deletion-code-n12"] = {"program": "words", "test": "deletion1", "cells": [{"n": 12, "beat": 316}],
                                 "measure": "number of words", "direction": "above", "record": 316,
                                 "max_words": 4096, "limits": L(), "not_checked": UPPER + "; length 13 "
                                 "(mentioned in passing, not in what counts)"}
R["odd-cycle-power-independence"] = {
    "program": "words", "test": "cyclepower", "q": 7, "max_dim": 5,
    "cells": [{"n": 4, "beat": 108}, {"n": 5, "beat": 367}],
    "measure": "number of words", "direction": "above", "record": 108, "max_words": 5000, "limits": L(),
    "not_checked": UPPER + "; C7^6 (> 1120), named in 'counts' but not among the statement's targets"}
R["shannon-capacity-c9-lower"] = {
    "program": "words", "test": "cyclepower", "q": 9, "max_dim": 7, "capacity": {"base": 81, "root": 3},
    "measure": "number of words N in dimension d, improving when N^3 > 81^d", "direction": "above",
    "record": "81^(1/3)", "max_words": 40000, "limits": L(cpu=120),
    "not_checked": "dimensions d >= 8 (an improvement there needs more than 124190 words: too slow here); "
                   "recursive 'valid tuple' constructions"}
R["subspace-code-a2-7-4-3"] = {"program": "words", "test": "subspace", "n": 7, "k": 3,
                               "cells": [{"n": 7, "beat": 333}], "measure": "number of subspaces",
                               "direction": "above", "record": 333, "max_words": 381, "limits": L(),
                               "not_checked": UPPER}

for g, rec in ((13, 272), (14, 372), (15, 620), (16, 702)):
    R["cage-3-%d" % g] = {"program": "graphs", "test": "cage", "degree": 3, "girth": g, "measure": "vertices",
                          "direction": "below", "record": rec, "max_vertices": 2000, "max_edges": 3000,
                          "limits": L(), "not_checked": LOWER}
for k, D, rec in ((3, 5, 70), (3, 6, 132), (3, 8, 360), (4, 3, 41), (5, 3, 76), (8, 2, 57)):
    R["degdiam-%d-%d" % (k, D)] = {"program": "graphs", "test": "degdiam", "degree": k, "diameter": D,
                                   "measure": "vertices", "direction": "above", "record": rec,
                                   "max_vertices": 2000, "max_edges": 8000, "limits": L(), "not_checked": UPPER}

for n, rec in ((17, 71), (18, 77), (24, 120), (32, 185)):
    R["sortnet-size-%d" % n] = {"program": "networks", "test": "sort", "wires": [n], "measure": "size",
                                "direction": "below", "record": rec, "max_comparators": 400,
                                "limits": L(cpu=120 if n > 24 else 60), "not_checked": LOWER}
R["sortnet-depth-18"] = {"program": "networks", "test": "sort", "wires": [18], "measure": "depth",
                         "direction": "below", "record": 11, "max_comparators": 400, "limits": L(),
                         "not_checked": LOWER + " (UNSAT certificate)"}
R["sortnet-depth-29"] = {"program": "networks", "test": "sort", "wires": [29, 30, 31, 32], "measure": "depth",
                         "direction": "below", "record": 14, "max_comparators": 400,
                         "limits": L(cpu=120), "not_checked": LOWER}
R["merging-network-open-sizes"] = {
    "program": "networks", "test": "merge", "measure": "size", "direction": "below",
    "pairs": {"6,25": 61, "7,25": 65, "8,15": 44, "8,23": 64, "8,25": 69, "9,15": 47, "9,23": 68, "9,24": 70},
    "record": "Batcher C(m,n) for the pair", "max_comparators": 200, "limits": L(),
    "not_checked": "lower-bound certificates (Tomar's lead-pattern potentials) that would settle M(m,n) = C(m,n)"}

for s, rec in (((3, 3, 4), 29), ((3, 4, 4), 38), ((4, 4, 5), 61), ((5, 5, 5), 93), ((6, 6, 6), 153)):
    R["matmul-rank-%d%d%d" % s] = {"program": "matmul", "shape": list(s), "measure": "rank", "direction": "below",
                                   "record": rec, "max_rank": s[0] * s[1] * s[2], "max_denominator_bits": 512,
                                   "limits": L(cpu=60, max_line=65536),
                                   "not_checked": "lower bounds; schemes over Q(i), other number fields or F2 "
                                                  "(the parser reads rationals only)"}

if __name__ == "__main__":
    probs = {p["id"]: p for p in json.load(open(sys.argv[1], encoding="utf-8"))["problems"]}
    out = os.path.join(sys.argv[2], "records")
    os.makedirs(out, exist_ok=True)
    assert len(R) == 37, len(R)
    for pid, r in sorted(R.items()):
        p = probs.get(pid)
        if p is None or pid in OFF:  # not listed, or switched off (README.md): the record stays as it was read
            print(pid, "left as it is")
            continue
        assert p["check"] == "file", pid
        r = dict(r, id=pid, title=p["title"],
                 statement_sha256=hashlib.sha256(p["statement"].encode("utf-8")).hexdigest())
        with open(os.path.join(out, pid + ".json"), "w", encoding="utf-8") as f:
            json.dump(r, f, indent=1, sort_keys=True, ensure_ascii=False)
            f.write("\n")
    print(len(R), "records written")
