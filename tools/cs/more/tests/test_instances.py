"""instances.py on small instances written here (no download): each test has an accepted answer, refusals, a wrong
instance hash (exit 2, our error), and a brute-force value computed independently.  python3 -I tests/test_instances.py"""
import itertools, hashlib, json, math, os, random, subprocess, sys, tempfile
H = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
T = tempfile.mkdtemp(); ok = bad = 0
def run(test, inst, ans, record, sha=None):
    open(os.path.join(T, "inst.txt"), "w").write(inst)
    rec = {"id": "t", "program": "instances", "test": test, "instance": "inst.txt", "record": record,
           "instance_sha256": sha or hashlib.sha256(inst.encode()).hexdigest(), "direction": "x",
           "limits": {"max_bytes": 1 << 20, "cpu_seconds": 60, "memory_mb": 512}}
    json.dump(rec, open(os.path.join(T, "r.json"), "w")); open(os.path.join(T, "a.txt"), "w").write(ans)
    p = subprocess.run([sys.executable, "-I", os.path.join(H, "instances.py"), os.path.join(T, "r.json"), os.path.join(T, "a.txt")], capture_output=True, text=True)
    o = json.loads(p.stdout); o["_rc"] = p.returncode; return o
def expect(label, o, verdict, value="any", reason=None):
    global ok, bad
    g = o["verdict"] == verdict and (value == "any" or o.get("value") == value) and (reason is None or reason in o.get("reason", ""))
    ok += g; bad += not g
    print("%-4s %-55s %-8s %s" % ("ok" if g else "FAIL", label, o["verdict"], o.get("reason", "")[:80]))
rnd = random.Random(4)
n = 6; A = [[rnd.randint(0, 9) for _ in range(n)] for _ in range(n)]; B = [[rnd.randint(0, 9) for _ in range(n)] for _ in range(n)]
inst = "%d\n\n" % n + "\n".join(" ".join(map(str, r)) for r in A) + "\n\n" + "\n".join(" ".join(map(str, r)) for r in B) + "\n"
best = min(itertools.permutations(range(n)), key=lambda p: sum(A[i][j] * B[p[i]][p[j]] for i in range(n) for j in range(n)))
bv = sum(A[i][j] * B[best[i]][best[j]] for i in range(n) for j in range(n)); ans = " ".join(str(x + 1) for x in best) + "\n"
expect("QAP n=6 optimum by brute force, record +1: accepted", run("qap", inst, ans, bv + 1), "accepted", bv)
expect("QAP optimum, record = optimum: no improvement", run("qap", inst, ans, bv), "refused", bv)
expect("QAP repeated entry", run("qap", inst, "1 1 2 3 4 5\n", 10 ** 9), "refused", reason="repeats")
o = run("qap", inst, ans, bv + 1, sha="0" * 64); expect("QAP instance hash wrong: our error (exit 2)", dict(o, verdict="refused" if o["_rc"] == 2 and o["verdict"] == "error" else "x"), "refused")
pts = [(rnd.randint(0, 50) + rnd.choice([0, 0.5, 0.25]), rnd.randint(0, 50)) for _ in range(7)]
inst = "NAME: t\nTYPE: TSP\nDIMENSION: 7\nEDGE_WEIGHT_TYPE: EUC_2D\nNODE_COORD_SECTION\n" + "".join("%d %s %s\n" % (i + 1, x, y) for i, (x, y) in enumerate(pts)) + "EOF\n"
d = lambda a, b: int(math.sqrt((pts[a][0] - pts[b][0]) ** 2 + (pts[a][1] - pts[b][1]) ** 2) + 0.5)
tours = [(0,) + p for p in itertools.permutations(range(1, 7))]
bt = min(tours, key=lambda t: sum(d(t[i], t[(i + 1) % 7]) for i in range(7))); bl = sum(d(bt[i], bt[(i + 1) % 7]) for i in range(7))
ans = "\n".join(str(x + 1) for x in bt) + "\n-1\n"
expect("TSP 7 cities optimum (float nint as TSPLIB), record +1: accepted", run("tsp", inst, ans, bl + 1), "accepted", bl)
expect("TSP city missing", run("tsp", inst, "\n".join(str(x + 1) for x in bt[:-1]) + "\n", 10 ** 9), "refused")
G = [(u, v) for u in range(1, 9) for v in range(u + 1, 9) if rnd.random() < 0.5]
inst = "c test\np edge 8 %d\n" % len(G) + "".join("e %d %d\n" % e for e in G)
col = None
for k in range(1, 9):
    for c in itertools.product(range(1, k + 1), repeat=8):
        if all(c[u - 1] != c[v - 1] for u, v in G): col = c; break
    if col: break
expect("colouring with chi colours (brute force), record chi+1: accepted", run("colour", inst, " ".join(map(str, col)) + "\n", k + 1), "accepted", k)
bc = list(col); u, v = G[0]; bc[v - 1] = bc[u - 1]
expect("one vertex recoloured: an edge is monochromatic", run("colour", inst, " ".join(map(str, bc)) + "\n", 99), "refused", reason="joins two vertices")
W = [(u, v, rnd.choice([1, -1, 2])) for u, v in G]
inst = "8 %d\n" % len(W) + "".join("%d %d %d\n" % e for e in W)
cuts = {s: sum(w for u, v, w in W if s[u - 1] != s[v - 1]) for s in ("".join(b) for b in itertools.product("01", repeat=8))}
s = max(cuts, key=cuts.get)
expect("max cut by brute force, record -1: accepted", run("maxcut", inst, s + "\n", cuts[s] - 1), "accepted", cuts[s])
expect("max cut, record = optimum: no improvement", run("maxcut", inst, s + "\n", cuts[s]), "refused", cuts[s])
expect("cut string too short", run("maxcut", inst, s[:-1] + "\n", 0), "refused", reason="characters")
print("test_instances: %d passed, %d failed" % (ok, bad)); sys.exit(1 if bad else 0)
