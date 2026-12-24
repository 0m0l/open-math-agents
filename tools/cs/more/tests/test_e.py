"""The five checkers on known objects: for each program one accepted example and several refused ones, most of
them against the real records. Everything is built here (no network).  python3 -I tests/test_e.py [fast|big]"""
import itertools, json, os, random, subprocess, sys, tempfile, time
H = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
TMP = tempfile.mkdtemp()
ok = bad = 0


def run(rec, text, name="a.txt"):
    if isinstance(rec, str):
        rf = os.path.join(H, "records", rec + ".json")
    else:
        rec = dict({"id": "test", "direction": "above", "limits": {"max_bytes": 1 << 20, "cpu_seconds": 60,
                    "memory_mb": 1024, "max_line": 1 << 20}}, **rec)
        rf = os.path.join(TMP, "r.json")
        json.dump(rec, open(rf, "w"))
        rec = rec["program"]
    prog = json.load(open(rf))["program"]
    af = os.path.join(TMP, name)
    open(af, "w").write(text)
    t = time.time()
    p = subprocess.run([sys.executable, "-I", os.path.join(H, prog + ".py"), rf, af], capture_output=True, text=True)
    o = json.loads(p.stdout)
    o["_rc"], o["_s"] = p.returncode, round(time.time() - t, 1)
    return o


def expect(label, o, verdict, value="any", reason=None):
    global ok, bad
    good = o["verdict"] == verdict and (value == "any" or o.get("value") == value) and \
        (reason is None or reason in o.get("reason", "")) and o["_rc"] == {"accepted": 0, "refused": 1}[verdict]
    ok += good
    bad += not good
    print("%-4s %-58s %-8s %5ss  %s" % ("ok" if good else "FAIL", label, o["verdict"], o["_s"], o.get("reason", "")[:90]))


def code(q, rows):
    return "code %d %d %d\n" % (q, len(rows[0]), len(rows)) + "".join("".join(map(str, r)) + "\n" for r in rows)


def golay():
    g = [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1]
    rows = []
    for i in range(12):
        r = [0] * 23
        for j, c in enumerate(g):
            r[i + j] = c
        rows.append(r + [sum(r) % 2])
    return rows


def lincodes(big):
    G = golay()
    LR = lambda q, n, k, rec, **kw: dict({"program": "lincodes", "q": q, "n": n, "k": k, "record": rec, "max_pairs": 10 ** 8}, **kw)
    expect("Golay [24,12,8], record 7: accepted", run(LR(2, 24, 12, 7), code(2, G)), "accepted", 8)
    expect("Golay [24,12,8], record 8: no improvement", run(LR(2, 24, 12, 8), code(2, G)), "refused", 8)
    G2 = [list(r) for r in G]
    G2[3][5] ^= 1
    o = run(LR(2, 24, 12, 7), code(2, G2))
    expect("Golay with one bit flipped: weight-7 word found", o, "refused", 7 if o.get("value") == 7 else "x")
    expect("dependent rows refused", run(LR(2, 24, 12, 7), code(2, G[:11] + [[a ^ b for a, b in zip(G[0], G[1])]])), "refused", reason="not independent")
    expect("wrong header", run(LR(2, 24, 12, 7), code(2, G).replace("code 2 24 12", "code 2 24 11")), "refused", reason="asks for")
    expect("symbol 2 in a binary row", run(LR(2, 24, 12, 7), code(2, G[:5] + [[2] + G[5][1:]] + G[6:])), "refused", reason="not a row")
    hexa = [[1, 0, 0, 1, 2, 2], [0, 1, 0, 2, 1, 2], [0, 0, 1, 2, 2, 1]]  # hexacode [6,3,4] over GF(4), w = 2
    expect("hexacode [6,3,4]_4, record 3: accepted", run(LR(4, 6, 3, 3), code(4, hexa)), "accepted", 4)
    expect("hexacode, record 4: no improvement", run(LR(4, 6, 3, 4), code(4, hexa)), "refused", 4)
    tg = [[1,0,0,0,0,0,0,1,1,1,1,1],[0,1,0,0,0,0,1,0,1,2,2,1],[0,0,1,0,0,0,1,1,0,1,2,2],
          [0,0,0,1,0,0,1,2,1,0,1,2],[0,0,0,0,1,0,1,2,2,1,0,1],[0,0,0,0,0,1,1,1,2,2,1,0]]  # ternary Golay [12,6,6]
    expect("ternary Golay [12,6,6]_3, record 5: accepted", run(LR(3, 12, 6, 5), code(3, tg)), "accepted", 6)
    sd = [[1 if j // 2 == i else 0 for j in range(80)] for i in range(40)]  # {00,11}^40: singly even self-dual, d=2
    o = run("singly-even-selfdual-80-40-16", code(2, sd))
    expect("[2,1,2]^40 (self-dual, singly even), real record: d = 2", o, "refused", 2)
    h8 = [[1,1,1,1,0,0,0,0],[0,0,1,1,1,1,0,0],[0,0,0,0,1,1,1,1],[1,0,1,0,1,0,1,0]]
    dd = [[0] * (8 * b) + r + [0] * (72 - 8 * b) for b in range(10) for r in h8]
    expect("10 x extended Hamming (doubly even): not singly even", run("singly-even-selfdual-80-40-16", code(2, dd)), "refused", reason="not singly even")
    nsd = [list(r) for r in sd]
    nsd[0][2] = 1
    expect("rows not orthogonal: not self-dual", run("singly-even-selfdual-80-40-16", code(2, nsd)), "refused", reason="not self-dual")
    rnd = random.Random(5)
    for i, q, n, k in (("lincode-q2-37-15", 2, 37, 15), ("lincode-q2-38-19", 2, 38, 19), ("lincode-q2-50-25", 2, 50, 25),
                       ("lincode-q3-26-13", 3, 26, 13)) + ((("lincode-q2-72-36", 2, 72, 36), ("lincode-q4-36-18", 4, 36, 18)) if big else ()):
        rows = [[rnd.randrange(q) for _ in range(n)] for _ in range(k)]
        expect("random [%d,%d]_%d, real record: below the target" % (n, k, q), run(i, code(q, rows)), "refused", reason="minimum distance is")
    if big:
        sd2 = [r[:] for r in sd]
        expect("[2,1,2]^40 again, time of the full 80-40 enumeration", run("singly-even-selfdual-80-40-16", code(2, sd2)), "refused", 2)


def qcodes(big):
    Q = lambda n, k, rec: {"program": "qcodes", "n": n, "k": k, "record": rec, "max_paulis": 2000000}
    five = "stabilizer 5 1\nXZZXI\nIXZZX\nXIXZZ\nZXIXZ\n"
    expect("[[5,1,3]], record 2: accepted", run(Q(5, 1, 2), five), "accepted", 3)
    expect("[[5,1,3]], record 3: no improvement", run(Q(5, 1, 3), five), "refused", 3)
    shor = "stabilizer 9 1\nZZIIIIIII\nIZZIIIIII\nIIIZZIIII\nIIIIZZIII\nIIIIIIZZI\nIIIIIIIZZ\nXXXXXXIII\nIIIXXXXXX\n"
    expect("Shor [[9,1,3]] (degenerate), record 2: accepted", run(Q(9, 1, 2), shor), "accepted", 3)
    expect("anticommuting generators", run(Q(5, 1, 2), five.replace("ZXIXZ", "ZXIXX")), "refused", reason="anticommute")
    expect("dependent generators", run(Q(5, 1, 2), "stabilizer 5 1\nXZZXI\nIXZZX\nXIXZZ\nXZZXI\n"), "refused")
    expect("bad letter", run(Q(5, 1, 2), five.replace("XZZXI", "XZZXA")), "refused", reason="letters")
    blk = lambda m: "stabilizer %d %d\n" % (4 * m, 2 * m) + "".join("I" * (4 * b) + P * 4 + "I" * (4 * (m - b - 1)) + "\n" for b in range(m) for P in "XZ")
    expect("6 x [[4,2,2]], real record qcode-24-12: d = 2", run("qcode-24-12", blk(6)), "refused", 2)
    expect("9 x [[4,2,2]], real record qcode-36-18: d = 2", run("qcode-36-18", blk(9)), "refused", 2)


def sequences(big):
    welch = " ".join(str(pow(3, i, 31)) for i in range(1, 31)) + "\n"
    expect("Welch Costas array of order 30, order 30 offered: accepted", run({"program": "sequences", "test": "costas", "orders": [30], "record": None}, welch), "accepted", 30)
    expect("Welch array 30, real record costas-32: wrong order", run("costas-32", welch), "refused", reason="asks for order")
    expect("two entries swapped: repeated vector", run({"program": "sequences", "test": "costas", "orders": [30], "record": None}, welch.replace("3 9", "9 3", 1)), "refused", reason="same vector")
    expect("not a permutation", run({"program": "sequences", "test": "costas", "orders": [30], "record": None}, welch.replace("3 9", "3 3", 1)), "refused", reason="repeats")
    rep = lambda t: " ".join(" ".join(str(x) for x in range(1, 12)) for _ in range(t)) + "\n"
    expect("1..11 eleven times (121), real record: no improvement", run("perm-supersequence-11", rep(11)), "refused", 121)
    expect("1..11 ten times: 11 10 ... 1 is missing", run("perm-supersequence-11", rep(10)), "refused", reason="11 10 9 8 7 6 5 4 3 2 1")
    expect("1..11 eleven times, record 122: accepted", run({"program": "sequences", "test": "supersequence", "symbols": 11, "max_length": 1000, "record": 122, "direction": "below"}, rep(11)), "accepted", 121)
    # an orientable sequence of order 5 found here by search, then the real record
    best = None
    for p in range(6, 11):
        for bits in itertools.product("01", repeat=p):
            s = "".join(bits)
            e = s + s[:4]
            blocks = [e[i:i + 5] for i in range(p)]
            if len(set(blocks + [b[::-1] for b in blocks])) == 2 * p:
                best = s
                break
    expect("orientable sequence of order 5, period %d: accepted" % len(best), run({"program": "sequences", "test": "orientable", "order": 5, "record": len(best) - 1}, best + "\n"), "accepted", len(best))
    expect("its rotation-reversal duplicate (s + s): repeated block", run({"program": "sequences", "test": "orientable", "order": 5, "record": 1}, best + best + "\n"), "refused", reason="equals the block")
    expect("random 70000 bits, real record: repeated block", run("orientable-sequence-17", "".join(random.Random(2).choice("01") for _ in range(70000)) + "\n"), "refused", reason="equals the block")


def gmul(a, b):
    p = 0
    for _ in range(8):
        if b & 1:
            p ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return p


def boolfn(big):
    inv = [0] + [next(b for b in range(1, 256) if gmul(a, b) == 1) for a in range(1, 256)]
    expect("inverse map of F_2^8, real record: uniformity 6", run("boomerang-uniformity-4-dim8", " ".join(map(str, inv)) + "\n"), "refused", 6)
    expect("inverse map, record moved to 7: accepted", run({"program": "boolfn", "test": "boomerang", "n": 8, "record": 7, "direction": "below"}, " ".join(map(str, inv)) + "\n"), "accepted", 6)
    bad = inv[:]
    bad[1] = bad[0]
    expect("not a permutation", run("boomerang-uniformity-4-dim8", " ".join(map(str, bad)) + "\n"), "refused", reason="not a permutation")
    rnd = random.Random(3)
    f = "".join(rnd.choice("01") for _ in range(2048))
    expect("random function n = 11, real record: no improvement", run("nonlinearity-records-odd-and-balanced", "11\n" + f + "\n"), "refused")
    expect("`balanced` on an unbalanced function", run("nonlinearity-records-odd-and-balanced", "11 balanced\n" + "1" * 1100 + "0" * 948 + "\n"), "refused", reason="not balanced")
    expect("n = 12 has no general record", run("nonlinearity-records-odd-and-balanced", "12\n" + "0" * 4096 + "\n"), "refused", reason="has no general record")
    bent = "".join(str((x & 1) * (x >> 1 & 1) ^ (x >> 2 & 1) * (x >> 3 & 1)) for x in range(16))  # bent, NL 6
    expect("bent function n = 4 (NL 6), record 5: accepted", run({"program": "boolfn", "test": "nonlinearity", "general": {"4": 5}, "balanced": {}, "record": 5}, "4\n" + bent + "\n"), "accepted", 6)
    # the AES S-box as a sum of monomials (algebraic normal form): one AND per monomial of degree >= 2
    sbox = [0] * 256
    for x in range(256):
        b = inv[x]
        s = 0x63
        for i in range(8):
            s ^= ((b >> i ^ b >> ((i + 4) % 8) ^ b >> ((i + 5) % 8) ^ b >> ((i + 6) % 8) ^ b >> ((i + 7) % 8)) & 1) << i
        sbox[x] = s
    lines, name = ["one = x0 XNOR x0", "zero = x0 XOR x0"], {0: "one"}
    for i in range(8):
        name[1 << i] = "x%d" % i
    for m in range(1, 256):
        if m not in name:
            lo = m & -m
            lines.append("m%d = %s AND x%d" % (m, name[m ^ lo], lo.bit_length() - 1))
            name[m] = "m%d" % m
    outs = []
    for i in range(8):
        a = [(sbox[x] >> i) & 1 for x in range(256)]
        for j in range(8):  # Moebius transform
            for x in range(256):
                if x >> j & 1:
                    a[x] ^= a[x ^ (1 << j)]
        cur = "zero"
        for m in range(256):
            if a[m]:
                lines.append("y%d_%d = %s XOR %s" % (i, m, cur, name[m]))
                cur = "y%d_%d" % (i, m)
        outs.append(cur)
    circ = "\n".join(lines) + "\noutput " + " ".join(outs) + "\n"
    expect("AES S-box from its ANF (247 ANDs), real record: no improvement", run("aes-sbox-and-count", circ), "refused", 247)
    expect("same circuit, record 248: accepted", run({"program": "boolfn", "test": "circuit", "record": 248, "max_gates": 5000, "direction": "below"}, circ), "accepted", 247)
    expect("one XOR turned into XNOR: wrong function", run("aes-sbox-and-count", circ.replace(" = zero XOR ", " = zero XNOR ", 1)), "refused", reason="wrong function")
    expect("wire used before definition", run("aes-sbox-and-count", "a = x0 AND b\nb = x1 XOR x2\noutput a a a a a a a a\n"), "refused", reason="before it is defined")
    # saturating sets: greedy random columns until every syndrome is covered
    cols, cov = [], {0}
    r10 = list(range(1, 1024))
    rnd.shuffle(r10)
    for v in r10:
        if len(cov) == 1024:
            break
        if v not in cov or True:
            new = {v} | {v ^ c for c in cols}
            if len(new - cov) > 0:
                cols.append(v)
                cov |= new
    txt = "".join(format(c, "010b") + "\n" for c in cols)
    expect("greedy saturating set r = 10 (%d columns), real record: no improvement" % len(cols), run("binary-covering-radius2-r10", txt), "refused", len(cols))
    expect("same set, record moved above it: accepted", run({"program": "boolfn", "test": "saturating", "cells": {"10": len(cols) + 1}, "max_columns": 2000, "record": len(cols) + 1, "direction": "below"}, txt), "accepted", len(cols))
    expect("same set without its last column: not covering", run("binary-covering-radius2-r10", "".join(txt.splitlines(True)[:-1])), "refused", reason="covering radius above 2")
    # covering arrays: CA(8;3,4,2) is all 8 rows of 4 columns' even-weight words? use all 16 words of length 4 minus nothing
    rows = ["".join(rnd.choice("01") for _ in range(21)) for _ in range(40)]
    ok3 = all(len({(r[a], r[b], r[c]) for r in rows}) == 8 for a, b, c in itertools.combinations(range(21), 3))
    expect("40 random rows, k = 21, real record: %s" % ("no improvement" if ok3 else "uncovered triple"), run("covering-array-binary-strength3", "\n".join(rows) + "\n"), "refused")
    full = ["".join(b) for b in itertools.product("01", repeat=5)]
    expect("all 32 words of length 5 as CA(32;3,5,2), record 33: accepted", run({"program": "boolfn", "test": "coveringarray", "strength": 3, "cells": {"5": 33}, "max_rows": 64, "record": 33, "direction": "below"}, "\n".join(full) + "\n"), "accepted", 32)
    expect("the 4 rows starting 000 removed: a pattern is missing", run({"program": "boolfn", "test": "coveringarray", "strength": 3, "cells": {"5": 33}, "max_rows": 64, "record": 33, "direction": "below"}, "\n".join(w for w in full if w[:3] != "000") + "\n"), "refused", reason="never show the pattern")


def chains(big):
    # a 3-bit binary counter has a 7-step shortest plan? build a chain 1 -> 2 -> ... by actions on 7 variables
    acts = ["action +%d +%d" % (i, i + 1) for i in range(1, 7)]
    txt = "vars 7\n" + "\n".join(acts) + "\nstart 1000000\ngoal 1111111\n"
    expect("chain of 6 actions, real record 50: no improvement", run("g-strips11-longest-plan-7", txt), "refused", 6)
    expect("same, record 5: accepted", run({"program": "chains", "test": "plan", "vars": 7, "record": 5, "max_actions": 1000}, txt), "accepted", 6)
    expect("goal unreachable", run("g-strips11-longest-plan-7", txt.replace("start 1000000", "start 0000000")), "refused", reason="cannot be reached")
    expect("bad literal", run("g-strips11-longest-plan-7", txt.replace("+6 +7", "+6 +8")), "refused", reason="not a literal")
    R, S = [[1, 2], [0, 1], [3, 1]], [[1, 0, 2], [1, 1, 0]]  # R 3x2, S 2x3
    RS = [[sum(R[i][t] * S[t][j] for t in range(2)) for j in range(3)] for i in range(3)]
    SR = [[sum(S[i][t] * R[t][j] for t in range(3)) for j in range(2)] for i in range(2)]
    step = "step 3 2\n" + "".join(" ".join(map(str, r)) + "\n" for r in R) + "".join(" ".join(map(str, r)) + "\n" for r in S)
    rec = {"program": "chains", "test": "baker", "start": RS, "end": SR, "record": None, "max_size": 200, "max_steps": 1000, "max_work": 10 ** 7}
    expect("one-step chain RS -> SR: accepted", run(rec, step), "accepted", 1)
    expect("same step against the real k = 11 record: wrong start", run("baker-matrices-k11", step), "refused", reason="R*S is not")
    expect("negative entry", run(rec, step.replace("3 1", "-3 1")), "refused", reason="outside")


fast_only = len(sys.argv) < 2 or sys.argv[1] != "big"
for part in (lincodes, qcodes, sequences, boolfn, chains):
    print("--", part.__name__)
    part(not fast_only)
print("test_e: %d passed, %d failed" % (ok, bad))
sys.exit(1 if bad else 0)
