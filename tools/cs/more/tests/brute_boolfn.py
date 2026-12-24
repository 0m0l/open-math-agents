"""Independent checks of boolfn.py against the definitions, on small cases (plain loops, no shortcuts):
boomerang uniformity of random permutations of F_2^4 and F_2^5 from the BCT formula itself; nonlinearity of random
functions from the Walsh sum written out; saturating sets and covering arrays by listing every case."""
import itertools, json, os, random, subprocess, sys, tempfile
H = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
tmp = tempfile.mkdtemp(); rnd = random.Random(11); ok = bad = 0
def run(rec, text):
    rf, af = os.path.join(tmp, "r.json"), os.path.join(tmp, "a.txt")
    rec = dict(rec, id="t", program="boolfn", direction="below", limits={"max_bytes": 1 << 20, "cpu_seconds": 60, "memory_mb": 512})
    json.dump(rec, open(rf, "w")); open(af, "w").write(text)
    return json.loads(subprocess.run([sys.executable, "-I", os.path.join(H, "boolfn.py"), rf, af], capture_output=True, text=True).stdout)
def agree(cond, msg):
    global ok, bad
    if cond: ok += 1
    else: bad += 1; print("MISMATCH", msg)
for trial in range(12):
    n = 4 + trial % 2; N = 1 << n
    S = list(range(N)); rnd.shuffle(S); Si = [0]*N
    for x, y in enumerate(S): Si[y] = x
    bu = max(sum(1 for x in range(N) if Si[S[x] ^ b] ^ Si[S[x ^ a] ^ b] == a) for a in range(1, N) for b in range(1, N))
    o = run({"test": "boomerang", "n": n, "record": bu + 1}, " ".join(map(str, S)) + "\n")
    agree(o["value"] == bu and o["verdict"] == "accepted", (S, bu, o))
    o = run({"test": "boomerang", "n": n, "record": bu}, " ".join(map(str, S)) + "\n")
    agree(o["value"] == bu and o["verdict"] == "refused", (S, bu, o))
for trial in range(12):
    n = rnd.randint(2, 7); N = 1 << n
    f = [rnd.randint(0, 1) for _ in range(N)]
    nl = min(sum(1 for x in range(N) if f[x] != ((bin(w & x).count("1") + c) % 2)) for w in range(N) for c in (0, 1))
    for beat, want in ((nl - 1, "accepted"), (nl, "refused")):
        o = run({"test": "nonlinearity", "general": {str(n): beat}, "balanced": {}, "record": beat}, "%d\n%s\n" % (n, "".join(map(str, f))))
        agree(o["value"] == nl and o["verdict"] == want, (n, f, nl, o))
for trial in range(12):
    r = rnd.randint(3, 6); m = rnd.randint(2, 2 ** r - 1)
    cols = rnd.sample(range(1, 2 ** r), m)
    cov = {0} | set(cols) | {a ^ b for a in cols for b in cols}
    truth = len(cov) == 2 ** r
    o = run({"test": "saturating", "cells": {str(r): m + 1}, "max_columns": 100, "record": m + 1}, "".join(format(c, "0%db" % r) + "\n" for c in cols))
    agree((o["verdict"] == "accepted") == truth, (r, cols, truth, o))
for trial in range(12):
    k = rnd.randint(3, 6); N = rnd.randint(8, 14)
    rows = ["".join(rnd.choice("01") for _ in range(k)) for _ in range(N)]
    truth = all(len({tuple(r[c] for c in cs) for r in rows}) == 8 for cs in itertools.combinations(range(k), 3))
    o = run({"test": "coveringarray", "strength": 3, "cells": {str(k): N + 1}, "max_rows": 100, "record": N + 1}, "\n".join(rows) + "\n")
    agree((o["verdict"] == "accepted") == truth, (rows, truth, o))
print("brute_boolfn: %d agree, %d differ" % (ok, bad)); sys.exit(1 if bad else 0)
