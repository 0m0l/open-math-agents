"""Published objects: published answers must be refused, the real definitions must agree.
    python3 -I tests/test_known.py"""
import json, os, subprocess, sys, tempfile
H = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
K = os.path.join(H, "tests", "known")
ok = bad = 0


def run(prog, rec, text, **over):
    r = json.load(open(os.path.join(H, "records", rec + ".json")))
    r.update(over)
    with tempfile.TemporaryDirectory() as d:
        rp, ap = os.path.join(d, "r.json"), os.path.join(d, "a.txt")
        json.dump(r, open(rp, "w"))
        open(ap, "w").write(text)
        p = subprocess.run([sys.executable, "-I", os.path.join(H, prog + ".py"), rp, ap], capture_output=True, text=True)
    return json.loads(p.stdout)


def expect(name, v, verdict, value=None, reason=None):
    global ok, bad
    good = v["verdict"] == verdict and (value is None or v.get("value") == value) and (reason is None or reason in v["reason"])
    print("%-4s %-62s %s %s %s" % ("ok" if good else "FAIL", name, v["verdict"], v.get("value"), v["reason"][:70]))
    ok += good
    bad += not good


# 1. orientable order 17, period 63578 (van den Berg, Zenodo, Nov/Dec 2026): known, must not be accepted
_h = [l for l in open(os.path.join(K, "orientable17_63578.hex")) if not l.startswith("#")][0].strip()
seq = bin(int(_h, 16))[2:].zfill(len(_h) * 4)[-63578:]
w = {}
ext = seq + seq[:16]
allw = [ext[i:i + 17] for i in range(len(seq))]
assert len(set(allw) | {x[::-1] for x in allw}) == 2 * len(seq), "own check: not orientable"
expect("orientable 63578 (published) refused", run("sequences", "orientable-sequence-17", seq + "\n"), "refused", 63578)
expect("orientable 63578 against the old record 63135 (was accepted)",
       run("sequences", "orientable-sequence-17", seq + "\n", record=63135), "accepted", 63578)

# 2. AES: NIST's 28-AND circuits, forward and inverse, written in NIST's bit order
for f in ("aes_a28_nist", "aes_inv_a28_nist"):
    t = open(os.path.join(K, f + ".txt")).read()
    expect(f + " refused, 28 AND", run("boolfn", "aes-sbox-and-count", t), "refused", 28, "no improvement")
    expect(f + " with record 29: accepted", run("boolfn", "aes-sbox-and-count", t, record=29), "accepted", 28)
    lines = t.splitlines()
    i = next(k for k, l in enumerate(lines) if " XOR " in l)
    lines[i] = lines[i].replace(" XOR ", " XNOR ")
    expect(f + " one XOR made XNOR: wrong function", run("boolfn", "aes-sbox-and-count", "\n".join(lines) + "\n", record=29),
           "refused", None, "wrong function")

# 3. Wu's 50 columns (arXiv:2608.27494, LSB-first integers): the record itself; minus one column: not covering
WU = [1, 2, 4, 15, 16, 32, 65, 86, 128, 173, 183, 202, 212, 247, 256, 297, 320, 329, 341, 366, 373, 381, 391, 403, 438,
      460, 479, 491, 502, 559, 576, 608, 653, 734, 742, 754, 771, 777, 789, 821, 846, 855, 869, 881, 893, 897, 927, 981,
      1003, 1004]
cols = ["".join(str(c >> i & 1) for i in range(10)) for c in WU]
expect("Wu's 50-set refused (= record)", run("boolfn", "binary-covering-radius2-r10", "\n".join(cols) + "\n"), "refused", 50)
expect("Wu's 50-set minus column 381: not covering", run("boolfn", "binary-covering-radius2-r10",
       "\n".join(c for c, x in zip(cols, WU) if x != 381) + "\n"), "refused", 49, "covering radius above 2")

# 4. Kavut-Yucel 9-variable NL 242 (arXiv:0808.0684), plus bent g on 2 / 4 variables: 996 and 4040, the records
f9 = bin(int("68B7EF2DA03B0D3EA00DB6A96DD99AEAFDB9C842B6D5DC8C4526CE0DD29020DB"
             "B75FE3314568344E73688FF0CB2482E065231869E1AA4583765CC491F8A8DB12", 16))[2:].zfill(512)


d = [sum((int(f9[x]) ^ (bin(a & x).count("1") & 1)) for x in range(512)) for a in range(512)]
assert min(min(d), 512 - max(d)) == 242
bent2 = "0001"
bent4 = format(0x0356, "016b")  # a bent function of 4 variables (NL 6)
for g, n, rec in ((bent2, 11, 996), (bent4, 13, 4040)):
    tt = "".join(str(int(a) ^ int(b)) for a in g for b in f9)
    expect("Kavut-Yucel 242 + bent: n=%d gives %d, refused" % (n, rec),
           run("boolfn", "nonlinearity-records-odd-and-balanced", "%d\n%s\n" % (n, tt)), "refused", rec)

# 5. lincodes / qcodes: a recorded answer (record raised to the target) does not let the same object in again
G = []
g = [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1]  # generator polynomial of the binary Golay code [23,12,7]
for i in range(12):
    row = [0] * 23
    for j, c in enumerate(g):
        row[i + j] = c
    G.append(row + [sum(row) % 2])
gol = "code 2 24 12\n" + "".join("".join(map(str, r)) + "\n" for r in G)
lin = dict(q=2, n=24, k=12, record=7, target=8, title="", id="lincode-q2-37-15")
expect("Golay [24,12,8] vs record 7: accepted", run("lincodes", "lincode-q2-37-15", gol, **lin), "accepted", 8)
lin["record"] = 8
expect("same code after the record is raised to 8: refused", run("lincodes", "lincode-q2-37-15", gol, **lin), "refused", 8)
steane = "stabilizer 7 1\nIIIXXXX\nIXXIIXX\nXIXIXIX\nIIIZZZZ\nIZZIIZZ\nZIZIZIZ\n"
expect("Steane [[7,1,3]] vs record 2: accepted", run("qcodes", "qcode-24-12", steane, n=7, k=1, record=2, target=3), "accepted", 3)
expect("Steane after the record is raised to 3: refused", run("qcodes", "qcode-24-12", steane, n=7, k=1, record=3, target=3),
       "refused", 3)

# 6. covering arrays: only the cells the page counts
expect("k = 23 no longer offered", run("boolfn", "covering-array-binary-strength3", "0" * 23 + "\n"), "refused", None, "not offered")
print("test_known: %d passed, %d failed" % (ok, bad))
sys.exit(1 if bad else 0)
