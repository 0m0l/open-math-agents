"""Independent check of lincodes.py: random small codes over GF(2), GF(3), GF(4); minimum distance by listing every
codeword (plain arithmetic, no bit tricks), compared with the checker's verdict for records d-1 and d."""
import itertools, json, os, random, subprocess, sys, tempfile
H = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
def mul4(a, b):
    r = 0
    for i in range(2):
        if (b >> i) & 1: r ^= a << i
    if r & 4: r ^= 7
    return r
def lin(q, coefs, rows):
    n = len(rows[0]); v = [0]*n
    for c, r in zip(coefs, rows):
        for j in range(n):
            if q == 4: v[j] ^= mul4(c, r[j])
            else: v[j] = (v[j] + c*r[j]) % q
    return v
def rank(q, rows):
    return len({tuple(lin(q, c, rows)) for c in itertools.product(range(q), repeat=len(rows))}) == q**len(rows)
rnd = random.Random(7); ok = bad = 0
tmp = tempfile.mkdtemp()
for trial in range(36):
    q = [2, 3, 4][trial % 3]
    k = rnd.randint(2, {2: 9, 3: 6, 4: 5}[q]); n = rnd.randint(k + 1, 3 * k + 2)
    while True:
        rows = [[rnd.randrange(q) for _ in range(n)] for _ in range(k)]
        if rank(q, rows): break
    d = min(sum(1 for x in lin(q, c, rows) if x) for c in itertools.product(range(q), repeat=k) if any(c))
    f = os.path.join(tmp, "a.txt")
    open(f, "w").write("code %d %d %d\n" % (q, n, k) + "".join("".join(map(str, r)) + "\n" for r in rows))
    for recv in (d - 1, d):
        r = {"id": "t", "program": "lincodes", "q": q, "n": n, "k": k, "record": recv, "direction": "above",
             "max_pairs": 10**8, "limits": {"max_bytes": 65536, "cpu_seconds": 60, "memory_mb": 1024}}
        rf = os.path.join(tmp, "r.json"); json.dump(r, open(rf, "w"))
        o = json.loads(subprocess.run([sys.executable, "-I", os.path.join(H, "lincodes.py"), rf, f], capture_output=True, text=True).stdout)
        want = "accepted" if recv == d - 1 else "refused"
        good = o["verdict"] == want and (o["value"] == d)
        ok += good; bad += not good
        if not good: print("MISMATCH", q, n, k, d, recv, o)
print("brute_lincodes: %d agree, %d differ" % (ok, bad)); sys.exit(1 if bad else 0)
