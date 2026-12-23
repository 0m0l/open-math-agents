"""Builds tests/known/: objects in the checkers' formats, (1) converted from published files (read as data, never run)
and (2) constructed here. Run once; the outputs are kept, so the tests need no network.
    python3 -I tests/build_known.py <download dir> <checkers dir>
The download dir holds the files fetched on 23 Dec 2026 (names and URLs in SOURCES below)."""
import hashlib
import itertools
import json
import os
import re
import sys
import zipfile

D, OUT = sys.argv[1], os.path.join(sys.argv[2], "tests", "known")
os.makedirs(OUT, exist_ok=True)
SOURCES = []


def src(name, url):
    p = os.path.join(D, name)
    SOURCES.append("%s  %s  %s" % (hashlib.sha256(open(p, "rb").read()).hexdigest()[:16], name, url))
    return p


def write(name, lines, note):
    with open(os.path.join(OUT, name), "w") as f:
        f.write("# %s\n" % note)
        for l in lines:
            f.write(l + "\n")


# ---------- word lists ----------
for f, url in (("cw18.txt", "https://aeb.win.tue.nl/codes/cwc/d6/a18.6.5.69"),
               ("cw27.txt", "https://aeb.win.tue.nl/codes/cwc/d8/a27.8.5.31")):
    w = [l.strip() for l in open(src(f, url)) if l.strip()]
    write(f.replace(".txt", ".words"), w, "Brouwer's table, %d words, from %s" % (len(w), url))

Z = zipfile.ZipFile(src("duic.zip", "https://zenodo.org/records/23894068 (research-results-v1.1.0.zip)"))
for i in Z.infolist():
    m = re.search(r"code_n(\d+)_M(\d+)\.json$", i.filename)
    if m:
        w = json.loads(Z.read(i))
        assert all(isinstance(x, str) for x in w)
        write("triff_n%s_M%s.words" % m.groups(), w, "Duic, Zenodo 10.5281/zenodo.23788112, %s" % i.filename)
Z = zipfile.ZipFile(src("c7.zip", "https://zenodo.org/records/24684106 (c7-ansatz-optimality-v1.0.2.zip)"))
for i in Z.infolist():
    m = re.search(r"sets/d([3-6])_(\d+)\.txt$", i.filename)
    if m:
        w = ["".join(l.split()) for l in Z.read(i).decode().splitlines() if l.strip()]
        write("c7_d%s_%s.words" % m.groups(), w, "meLink, Zenodo 10.5281/zenodo.24684106, %s" % i.filename)

# MIPLIB sorrell7: x_i is the 11-bit word i - 1; checked against the instance's edge constraints con_a_b
import gzip
mps = gzip.open(src("s7.mps.gz", "https://miplib.zib.de/WebData/instances/sorrell7.mps.gz")).read().decode()
edges = set(tuple(sorted(int(x) - 1 for x in m)) for m in re.findall(r"\n G  con_(\d+)_(\d+)", mps))
conf = lambda x, y: max(bin(x & ~y).count("1"), bin(y & ~x).count("1")) < 2
assert all(conf(a, b) for a, b in edges)
assert len(edges) == sum(conf(a, b) for a in range(2048) for b in range(a)), "x_i is not word i - 1"
sol = gzip.open(src("s7.sol.gz", "https://miplib.zib.de/downloads/solutions/sorrell7/8/sorrell7.sol.gz")).read().decode()
xs = sorted(int(m) - 1 for m in re.findall(r"^x_(\d+)\s+1\s*$", sol, re.M))
write("sorrell7_198.words", [format(x, "011b") for x in xs], "MIPLIB sorrell7 solution 8 (objective -198)")

# constructions
vt = [format(x, "012b") for x in range(4096) if sum((i + 1) * int(c) for i, c in enumerate(format(x, "012b"))) % 13 == 0]
write("vt0_12.words", vt, "VT_0(12) = {x : sum i x_i = 0 mod 13}, %d words" % len(vt))


def cyclic_codes(n):
    """generator polynomials of the binary cyclic codes of length n, as ints (bit i = x^i)"""
    def mul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a, b = a << 1, b >> 1
        return r

    def mod(a, b):
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        return a
    xn1 = (1 << n) | 1
    return [g for g in range(2, 1 << 10) if g & 1 and mod(xn1, g) == 0], mul


gs, mul = cyclic_codes(17)
g = next(g for g in gs if g.bit_length() == 9)  # degree 8: the [17,9] quadratic-residue code
words = []
for msg in range(512):
    c = mul(msg, g)
    bits = format(c, "017b")[::-1]
    words.append(bits + str(bits.count("1") % 2))
write("qr18_512.words", words, "extended binary QR code [18,9,6], 512 words (built here)")

# Paley Hadamard matrix of order 24 (q = 23): rows and complements, length 24, distance 12
q = 23
qr = {(x * x) % q for x in range(1, q)}
chi = lambda x: 0 if x % q == 0 else (1 if x % q in qr else -1)
H = [[1] * 24] + [[1] + [(-1 if i == j else chi(j - i)) for j in range(q)] for i in range(q)]
assert all(sum(a * b for a, b in zip(H[i], H[j])) == 0 for i in range(24) for j in range(i))
rows = ["".join("1" if v < 0 else "0" for v in r) for r in H]
code24 = rows + ["".join("1" if c == "0" else "0" for c in r) for r in rows]
write("had25_48.words", [w + "0" for w in code24], "Hadamard (Paley 23) code + a zero column: 48 words, n 25, d 12")
c22 = [w[:22] for w in code24]
write("had22_48.words", c22, "Hadamard code punctured twice: 48 words, n 22, d 10")
write("had21_24.words", [w[1:] for w in c22 if w[0] == "0"], "the same, shortened: n 21, d 10")

# hexacode [6,3,4] over GF(4) = {0,1,w,w^2} as 0,1,2,3 (addition = xor)
M = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
G = [[1, 0, 0, 1, 2, 2], [0, 1, 0, 2, 1, 2], [0, 0, 1, 2, 2, 1]]
hexa = set()
for co in itertools.product(range(4), repeat=3):
    v = [0] * 6
    for c, r in zip(co, G):
        v = [a ^ M[c][b] for a, b in zip(v, r)]
    hexa.add("".join(map(str, v)))
write("hexacode_64.words", sorted(hexa), "hexacode [6,3,4] over GF(4), 64 words")


def lexicode(qq, n, d):
    out = []
    for w in itertools.product(range(qq), repeat=n):
        if all(sum(a != b for a, b in zip(w, u)) >= d for u in out):
            out.append(w)
    return ["".join(map(str, w)) for w in out]


t73 = lexicode(3, 7, 3)
write("ternary_lex_7_3.words", t73, "ternary lexicode n 7, d 3: %d words" % len(t73))

# C9^3: {(x, y, 2x + 4y mod 9)}: 81 words (2, 4, 6, 7 = +-a, +-b, +-(a+b), +-(a-b) are never 0, +-1 mod 9)
write("c9_d3_81.words", ["%d%d%d" % (x, y, (2 * x + 4 * y) % 9) for x in range(9) for y in range(9)],
      "independent set of size 81 in C9^3 (built here)")
write("c9_d6_4096.words", ["".join(map(str, w)) for w in itertools.product((0, 2, 4, 6), repeat=6)],
      "{0,2,4,6}^6 in C9^6: 4096 words")

# subspace code: greedy over the 3-subspaces of GF(2)^7 in lexicographic order of their reduced bases
def rref3(a, b, c):
    rows = [a, b, c]
    out = []
    for bit in range(6, -1, -1):
        piv = next((r for r in rows if r >> bit & 1), None)
        if piv is None:
            continue
        rows.remove(piv)
        rows = [r ^ piv if r >> bit & 1 else r for r in rows]
        out = [r ^ piv if r >> bit & 1 else r for r in out] + [piv]
    return tuple(sorted(out, reverse=True)) if len(out) == 3 else None


subs = sorted({s for s in (rref3(*t) for t in itertools.combinations(range(1, 128), 3)) if s})
used, chosen = set(), []
for s in subs:
    a, b, c = s
    pts = sorted({a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c})
    prs = set(itertools.combinations(pts, 2))
    if not prs & used:
        used |= prs
        chosen.append(" ".join(format(r, "07b") for r in s))
write("subspace_greedy.words", chosen, "greedy constant-dimension code (7,4;3): %d subspaces" % len(chosen))


# ---------- graphs ----------
def g6_edges(s):
    s = s.strip()
    if s.startswith(">>graph6<<"):
        s = s[10:]
    v = [ord(c) - 63 for c in s]
    if v[0] < 63:
        n, v = v[0], v[1:]
    else:
        n, v = (v[1] << 12) | (v[2] << 6) | v[3], v[4:]
    bits = [(x >> (5 - i)) & 1 for x in v for i in range(6)]
    e, k = [], 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                e.append((i, j))
            k += 1
    return n, e


def s6_edges(s):
    s = s.strip()
    assert s[0] == ":"
    v = [ord(c) - 63 for c in s[1:]]
    if v[0] < 63:
        n, v = v[0], v[1:]
    else:
        n, v = (v[1] << 12) | (v[2] << 6) | v[3], v[4:]
    k = (n - 1).bit_length()
    bits = [(x >> (5 - i)) & 1 for x in v for i in range(6)]
    e, cur, p = [], 0, 0
    while p + 1 + k <= len(bits):
        b = bits[p]
        x = int("".join(map(str, bits[p + 1:p + 1 + k])), 2) if k else 0
        p += 1 + k
        if b:
            cur += 1
        if x > cur:
            cur = x
        elif x < n and cur < n:
            e.append((x, cur))
    return n, e


def write_graph(name, n, e, note):
    e = sorted({(min(a, b), max(a, b)) for a, b in e})
    write(name, ["%d %d" % (n, len(e))] + ["%d %d" % x for x in e], note)


for gg, n in ((13, 272), (14, 372), (14, 384), (15, 620)):
    url = "https://houseofgraphs.org/data/cages/k3_g%d_n%d.g6" % (gg, n)
    nn, e = g6_edges(open(src("c_%d.g6" % n, url)).readline())
    write_graph("cage_3_%d_%d.graph" % (gg, n), nn, e, "House of Graphs " + url)
nn, e = s6_edges(open(src("c702.s6", "https://raw.githubusercontent.com/daniel-munro/leaps-in-bounds/main/"
                                     "certificates/cage/cage-3-16-upper-702.s6")).readline())
write_graph("cage_3_16_702.graph", nn, e, "leapsinbounds.org certificate cage-3-16-upper-702 (sparse6)")

B = "https://web.mat.upc.edu/francesc.comellas/delta-d/desc_g/adjacencies/"
for f, name, url in (("dd35z.txt", "dd_3_5_70", "adjD5/AlFiYe70_Z_adjlist.txt"),
                     ("dd36.txt", "dd_3_6_132", "adjD6/Exoo_132_NXadjlist.txt"),
                     ("dd38.txt", "dd_3_8_360", "adjD8/360-deg3-D8_adjlist.txt"),
                     ("dd43.txt", "dd_4_3_41", "adjD3/deg4D3-41_1a_allwr_adjlist.txt"),
                     ("dd53.txt", "dd_5_3_76", "adjD3/graph_5_3_n76.txt")):
    lab, e = {}, []
    for l in open(src(f, B + url)):
        t = l.split("#")[0].split()
        if not t:
            continue
        ids = [lab.setdefault(x, len(lab)) for x in t]
        e += [(ids[0], y) for y in ids[1:]]
    write_graph(name + ".graph", len(lab), e, "Comellas table " + B + url)
e = []
for i, l in enumerate(x for x in open(src("dd82.txt", B + "adjD2/G8_2.adj")) if x.strip()):
    e += [(i, int(y)) for y in l.split() if int(y) != i]
write_graph("dd_8_2_57.graph", 57, e, "Comellas table " + B + "adjD2/G8_2.adj (row i: neighbours of i)")

# ---------- comparator networks ----------
html = open(src("sn.html", "https://bertdobbelaere.github.io/sorting_networks_extended.html")).read()
for key in ("N17L71D12", "N18L77D12", "N18L78D11", "N24L120D13", "N29L165D14", "N32L185D14"):
    i = html.find('id="%s"' % key)
    j = html.find("</p>", i)
    comps = [tuple(map(int, m)) for m in re.findall(r"\((\d+),(\d+)\)", html[i:j])]
    n = int(re.match(r"N(\d+)", key).group(1))
    write("sort_%s.net" % key, ["sort %d" % n] + ["%d %d" % c for c in comps], "Dobbelaere's list, " + key)


def omerge(xs, ys):
    """Batcher's odd-even merge of sorted sequences on wires xs and ys (any lengths): (comparators as
    (wire getting the min, wire getting the max), the wires of the output in increasing order)"""
    if not xs or not ys:
        return [], xs + ys
    if len(xs) == 1 and len(ys) == 1:
        return [(xs[0], ys[0])], [xs[0], ys[0]]
    c1, v = omerge(xs[0::2], ys[0::2])
    c2, w = omerge(xs[1::2], ys[1::2])
    comps, z = c1 + c2, [v[0]]
    for i in range(len(w)):
        if i + 1 < len(v):
            comps.append((w[i], v[i + 1]))
            z += [w[i], v[i + 1]]
        else:
            z.append(w[i])
    z += v[len(w) + 1:]
    return comps, z


def untangle(comps, n):
    """Knuth 5.3.4 ex. 16: a standard network (min on the smaller wire) from one whose comparators may be reversed"""
    sig = list(range(n))
    out = []
    for a, b in comps:
        x, y = sig[a], sig[b]
        if x < y:
            out.append((x, y))
        else:
            out.append((y, x))
            sig[a], sig[b] = sig[b], sig[a]
    return out


for pair in ("6,25", "7,25", "8,15", "8,23", "8,25", "9,15", "9,23", "9,24"):
    m, n = map(int, pair.split(","))
    net = untangle(omerge(list(range(m)), list(range(m, m + n)))[0], m + n)
    write("merge_%d_%d.net" % (m, n), ["merge %d %d" % (m, n)] + ["%d %d" % c for c in net],
          "Batcher-type odd-even merge (built here), %d comparators" % len(net))

# ---------- matrix multiplication ----------
for s in ("3x3x4", "3x4x4", "4x4x5", "5x5x5", "6x6x6"):
    import bz2
    txt = bz2.decompress(open(src(s + ".bz2", "https://fmm.univ-lille.fr/%s_tensor.mpl.bz2" % s), "rb").read()).decode()
    body = txt[txt.index("TriadSet"):]
    mats = re.findall(r"Matrix\((\d+), (\d+), \[(\[.*?\])\]\)", body, re.S)
    assert len(mats) % 3 == 0 and body.count("Triad(") == len(mats) // 3
    out = []
    for t in range(0, len(mats), 3):
        parts = []
        for r, c, ent in mats[t:t + 3]:
            nums = re.findall(r"-?\d+(?:/\d+)?", ent)
            assert len(nums) == int(r) * int(c)
            parts.append(" ".join(nums))
        out.append(" | ".join(parts))
    m, n, p = map(int, s.split("x"))
    write("matmul_%s.txt" % s, ["matmul %d %d %d" % (m, n, p)] + out,
          "fmm.univ-lille.fr %s_tensor.mpl, rank %d" % (s, len(out)))

with open(os.path.join(OUT, "SOURCES.txt"), "w") as f:
    f.write("sha256 (first 16 hex) of each downloaded file (23 Dec 2026), its name, its URL\n")
    f.write("\n".join(SOURCES) + "\n")
print("\n".join(sorted(os.listdir(OUT))))
