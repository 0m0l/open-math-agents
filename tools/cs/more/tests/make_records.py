"""Writes records/<id>.json for these problems, from the values in each page's own statement.
    python3 -I tests/make_records.py <content/cs/problems.json>
statement_sha256 pins the statement text (UTF-8) the record was read from: when it changes, read it, then run this again."""
import hashlib, json, os, sys

UPPER = "the upper-bound side (a proof that nothing better exists, with an exact certificate) is not checked here"
LOWER = "the lower-bound side (a proof of optimality) is not checked here"
NONEX = "a proof of non-existence is not checked here"


def L(max_bytes=1 << 16, cpu=60, mem=512, **kw):
    d = {"max_bytes": max_bytes, "cpu_seconds": cpu, "memory_mb": mem}
    d.update(kw)
    return d


def lin(q, n, k, rec, max_pairs=60000000, cpu=60, **kw):
    # target is fixed: the program measures "at least target", so a recorded answer must not lower the bar of a copy
    r = {"program": "lincodes", "q": q, "n": n, "k": k, "record": rec, "target": rec + 1, "direction": "above",
         "measure": "minimum distance (exact below the target, else 'at least' the target)",
         "max_pairs": max_pairs, "limits": L(cpu=cpu, mem=1024), "not_checked": UPPER}
    r.update(kw)
    return r


R = {}
R["lincode-q2-72-36"] = lin(2, 72, 36, 15, cpu=120)
R["lincode-q2-50-25"] = lin(2, 50, 25, 10)
R["lincode-q2-38-19"] = lin(2, 38, 19, 8)
R["lincode-q2-37-15"] = lin(2, 37, 15, 10)
R["lincode-q3-26-13"] = lin(3, 26, 13, 8)
R["lincode-q4-36-18"] = lin(4, 36, 18, 12, cpu=120)
R["singly-even-selfdual-80-40-16"] = lin(2, 80, 40, 14, cpu=120, target=16, selfdual=True,
    not_checked="a non-existence proof, and the neighbouring case (s-extremal [80,40,14], covering radius) are not checked "
                "here; the code's weights are even, so 'no word of weight below 16' is d = 16")
for i, (n, k, rec) in {"qcode-24-12": (24, 12, 4), "qcode-36-18": (36, 18, 5)}.items():
    R[i] = {"program": "qcodes", "n": n, "k": k, "record": rec, "target": rec + 1, "direction": "above", "max_paulis": 2000000,
            "measure": "distance (exact below the target, else 'at least' the target)", "limits": L(mem=1024),
            "not_checked": "the upper-bound side (an LP/SDP certificate) is not checked here"}
for n in (32, 33):
    R["costas-%d" % n] = {"program": "sequences", "test": "costas", "orders": [n], "record": None,
                          "direction": "above", "measure": "order (existence)", "limits": L(), "not_checked": NONEX}
R["perm-supersequence-11"] = {"program": "sequences", "test": "supersequence", "symbols": 11, "record": 101,
    "direction": "below", "max_length": 1000, "measure": "length", "limits": L(),
    "not_checked": LOWER + "; n = 12..15 (the page gives no bound for them) are not offered"}
R["orientable-sequence-17"] = {"program": "sequences", "test": "orientable", "order": 17, "record": 63578,
    "direction": "above", "measure": "period", "limits": L(max_bytes=1 << 20, max_line=1 << 20), "not_checked": UPPER}
R["boomerang-uniformity-4-dim8"] = {"program": "boolfn", "test": "boomerang", "n": 8, "record": 6,
    "direction": "below", "measure": "boomerang uniformity (BCT entries are even, so below 6 means 4 or less)",
    "limits": L(), "not_checked": NONEX}
R["nonlinearity-records-odd-and-balanced"] = {"program": "boolfn", "test": "nonlinearity", "record": None,
    "general": {"11": 996, "13": 4040, "15": 16276},
    "balanced": {"11": 992, "12": 2010, "13": 4036, "14": 8120, "15": 16272},
    "direction": "above", "measure": "nonlinearity", "limits": L(max_line=1 << 16), "not_checked": UPPER}
R["aes-sbox-and-count"] = {"program": "boolfn", "test": "circuit", "record": 28, "direction": "below",
    "max_gates": 2000, "measure": "AND gates", "limits": L(max_bytes=1 << 18),
    "not_checked": "lower bounds, circuits for the inverse S-box, and NIST's gate-count/depth goals are not checked here"}
R["binary-covering-radius2-r10"] = {"program": "boolfn", "test": "saturating", "cells": {"10": 50}, "record": 50,
    "direction": "below", "max_columns": 1100, "measure": "length (columns)", "limits": L(),
    "not_checked": LOWER + "; the neighbouring cells r = 8, 9, 11, 12 (no values on the page) are not offered"}
R["covering-array-binary-strength3"] = {"program": "boolfn", "test": "coveringarray", "strength": 3, "record": 19,
    "cells": {"21": 19, "22": 19},
    "direction": "below", "max_rows": 64, "measure": "rows N", "limits": L(),
    "not_checked": LOWER + "; only k = 21 and 22 with 18 rows are offered (what the page counts); the other open cells the statement names are not"}
R["g-strips11-longest-plan-7"] = {"program": "chains", "test": "plan", "vars": 7, "record": 50, "direction": "above",
    "max_actions": 1000, "measure": "length of the shortest plan", "limits": L(),
    "not_checked": "the larger question (superpolynomial plans, NP membership) is not checked here"}
R["baker-matrices-k11"] = {"program": "chains", "test": "baker", "start": [[1, 12], [11, 1]],
    "end": [[1, 132], [1, 1]], "record": None, "direction": "above", "max_size": 200, "max_steps": 1000,
    "max_work": 30000000, "measure": "number of steps (existence)", "limits": L(max_bytes=1 << 20, max_line=1 << 14),
    "not_checked": NONEX}

LINF = "first line `code q n k`, then k lines of n symbols 0..q-1 with nothing between them (rows of a generator matrix; GF(4): 2 = w, 3 = w^2); claim.json value = the distance asked (the program certifies \"at least\" it)"
PAGE = {
    "qcode": ("first line `stabilizer n k`, then n-k lines of n letters I, X, Y, Z (one stabilizer generator each); claim.json value = the distance asked (the program certifies \"at least\" it)",
              "distance at least %d"),
    "costas": ("one line: p(1) .. p(n), a permutation of 1..n, separated by spaces", "any Costas array of order %d"),
}
TEXT = {
    "costas-32": (PAGE["costas"][0], "any Costas array of order 32"),
    "costas-33": (PAGE["costas"][0], "any Costas array of order 33"),
    "perm-supersequence-11": ("one line: the sequence, symbols 1..11 separated by spaces", "length 100 or less"),
    "orientable-sequence-17": ("one line of 0s and 1s, read circularly", "period more than 63578"),
    "boomerang-uniformity-4-dim8": ("one line: S(0) .. S(255), decimal, separated by spaces (a permutation of 0..255)",
                                    "boomerang uniformity 4 (less than 6)"),
    "nonlinearity-records-odd-and-balanced": ("first line `n` or `n balanced`, second line the truth table f(0) .. f(2^n - 1) as 2^n characters 0/1",
        "nonlinearity above 996 / 4040 / 16276 (n = 11 / 13 / 15), balanced above 992 / 2010 / 4036 / 8120 / 16272 (n = 11 .. 15)"),
    "aes-sbox-and-count": ("lines `w = a AND b`, `w = a XOR b`, `w = a XNOR b` over inputs x0..x7, then `output y0 .. y7`; "
                           "x0 and y0 the least significant bits (NIST's order, x0 and y0 the most significant, is also read); the S-box or its inverse",
                           "27 AND gates or fewer"),
    "binary-covering-radius2-r10": ("one column per line: 10 characters 0/1, nonzero, all distinct", "49 columns or fewer"),
    "covering-array-binary-strength3": ("one row per line, 21 (or 22) characters 0/1", "18 rows"),
    "g-strips11-longest-plan-7": ("`vars 7`, then lines `action P E` (literals +i or -i, i in 1..7), then `start s` and `goal g` (7 characters 0/1)",
                                  "a shortest plan of 51 actions or more"),
    "baker-matrices-k11": ("blocks `step m n`, then m lines of n integers (R), then n lines of m integers (S); R1 S1 = [[1,12],[11,1]], "
                           "S_i R_i = R_(i+1) S_(i+1), S_L R_L = [[1,132],[1,1]]", "any valid chain"),
}
for _i, _r in R.items():
    if _r["program"] == "lincodes":
        TEXT[_i] = (LINF, "minimum distance %d or more" % _r["target"] + (", self-dual and singly even" if _r.get("selfdual") else ""))
    elif _r["program"] == "qcodes":
        TEXT[_i] = (PAGE["qcode"][0], PAGE["qcode"][1] % _r["target"])
for _i, (_f, _b) in TEXT.items():
    R[_i].update(format=_f, beat_text=_b)

if __name__ == "__main__":
    site = {p["id"]: p for p in json.load(open(sys.argv[1], encoding="utf-8"))["problems"]}
    out = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(__file__))), "records")
    for i, r in sorted(R.items()):
        p = site.get(i)
        if p is None:
            print(i, "is not listed: its record stays as it is")
            continue
        r = dict(r, id=i, title=p["title"], statement_from="site",
                 statement_sha256=hashlib.sha256(p["statement"].encode("utf-8")).hexdigest())
        with open(os.path.join(out, i + ".json"), "w") as f:
            json.dump(r, f, indent=1, sort_keys=True)
            f.write("\n")
    print("%d records written" % len(R))
