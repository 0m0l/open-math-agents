"""Benchmark instances read from a pinned public file: quadratic assignment, Euclidean TSP, graph colouring, max cut.

    python3 -I instances.py records/<problem id>.json <answer file>

The record names the instance file ("instance", a path relative to the records folder) and its SHA-256
("instance_sha256"); a missing file or another hash is OUR error (exit 2), never the contributor's. The instance is
ours and trusted only as data; the answer is the contributor's.
record "test":
  qap     QAPLIB .dat (n, then the n x n matrices A and B). Answer: one line, a permutation p(1)..p(n) of 1..n.
          Value sum_ij A[i][j] B[p(i)][p(j)] in integers; accepted below the record.
  tsp     TSPLIB with EDGE_WEIGHT_TYPE EUC_2D and NODE_COORD_SECTION (coordinates are decimals, read exactly as
          fractions). Answer: the city numbers of a tour, whitespace separated (an optional trailing -1 or EOF line
          is allowed), each city once. Length = sum of nint(sqrt(dx^2 + dy^2)), nint computed exactly (halves round
          up); accepted below the record.
  colour  DIMACS .col (`p edge n m`, `e u v`). Answer: n colours (integers >= 1), whitespace separated, vertex 1
          first. Every edge must join two colours that differ; value = number of colours used, accepted below.
  maxcut  G-set format (`n m`, then `u v w`). Answer: n characters 0/1 (vertex 1 first). Value = total weight of the
          edges whose ends differ; accepted above the record.
"""
import hashlib
import importlib.util
import math
import os
from fractions import Fraction

_spec = importlib.util.spec_from_file_location(
    "_cs_common", os.path.join(os.path.dirname(os.path.realpath(__file__)), "_common.py"))
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)
Refuse, short = C.Refuse, C.short


def instance(rec):
    import sys
    path = os.path.join(os.path.dirname(os.path.realpath(sys.argv[1])), rec["instance"])
    try:
        data = open(path, "rb").read()
    except OSError as e:
        raise SystemExit("instance file %s cannot be read: %s" % (rec["instance"], e.strerror))
    if hashlib.sha256(data).hexdigest() != rec["instance_sha256"]:
        raise SystemExit("instance file %s does not have the pinned SHA-256" % rec["instance"])
    return data.decode("ascii")


def tokens(lines):
    out = []
    for no, line in lines:
        out.extend((no, t) for t in line.split())
    return out


def perm_of(toks, n):
    if len(toks) != n:
        raise Refuse("%d numbers, %d expected" % (len(toks), n))
    p = [C.parse_int(t, no, 1, n, "entry") for no, t in toks]
    if len(set(p)) != n:
        raise Refuse("not a permutation of 1..%d: some value repeats" % n)
    return p


def qap(rec, lines):
    nums = [int(x) for x in instance(rec).split()]
    n = nums[0]
    A = [nums[1 + i * n:1 + (i + 1) * n] for i in range(n)]
    B = [nums[1 + n * n + i * n:1 + n * n + (i + 1) * n] for i in range(n)]
    if len(nums) != 1 + 2 * n * n:
        raise SystemExit("instance: %d numbers, %d expected" % (len(nums), 1 + 2 * n * n))
    p = [x - 1 for x in perm_of(tokens(lines), n)]
    cost = sum(A[i][j] * B[p[i]][p[j]] for i in range(n) for j in range(n))
    return {"value": cost, "improved": cost < rec["record"]}


def nint_sqrt(q):
    """round(sqrt(q)) for a nonnegative Fraction q, halves rounded up, exactly."""
    r = math.isqrt(q.numerator // q.denominator)
    while (r + 1) * (r + 1) <= q:
        r += 1
    # sqrt(q) >= r + 1/2  iff  q >= (r + 1/2)^2
    return r + 1 if q >= Fraction(2 * r + 1, 2) ** 2 else r


def tsp(rec, lines):
    text = instance(rec).split("\n")
    head, coords, inside = {}, {}, False
    for line in text:
        s = line.strip()
        if not s:
            continue
        if s.startswith("NODE_COORD_SECTION"):
            inside = True
            continue
        if s.startswith("EOF"):
            break
        if inside:
            i, x, y = s.split()
            coords[int(i)] = (Fraction(x), Fraction(y))
        elif ":" in s:
            k, v = s.split(":", 1)
            head[k.strip()] = v.strip()
    if head.get("EDGE_WEIGHT_TYPE") != "EUC_2D":
        raise SystemExit("instance: only EUC_2D is read here")
    n = int(head["DIMENSION"])
    toks = tokens(lines)
    if toks and toks[-1][1] in ("-1", "EOF"):
        toks = toks[:-1]
    t = perm_of(toks, n)
    L = 0
    for a, b in zip(t, t[1:] + t[:1]):
        (x1, y1), (x2, y2) = coords[a], coords[b]
        L += nint_sqrt((x1 - x2) ** 2 + (y1 - y2) ** 2)
    return {"value": L, "improved": L < rec["record"]}


def colour(rec, lines):
    n, edges = None, []
    for line in instance(rec).split("\n"):
        f = line.split()
        if f and f[0] == "p":
            n = int(f[2])
        elif f and f[0] == "e":
            edges.append((int(f[1]), int(f[2])))
    toks = tokens(lines)
    if len(toks) != n:
        raise Refuse("%d colours, %d expected (one per vertex)" % (len(toks), n))
    c = [None] + [C.parse_int(t, no, 1, n, "colour") for no, t in toks]
    for u, v in edges:
        if c[u] == c[v]:
            raise Refuse("edge %d-%d joins two vertices of colour %d" % (u, v, c[u]))
    k = len(set(c[1:]))
    return {"value": k, "improved": k < rec["record"]}


def maxcut(rec, lines):
    f = instance(rec).split()
    n, m = int(f[0]), int(f[1])
    E = [(int(f[2 + 3 * i]), int(f[3 + 3 * i]), int(f[4 + 3 * i])) for i in range(m)]
    s = "".join(line for _, line in lines)
    if len(s) != n or set(s) - {"0", "1"}:
        raise Refuse("the answer must be %d characters 0/1" % n)
    w = sum(c for u, v, c in E if s[u - 1] != s[v - 1])
    return {"value": w, "improved": w > rec["record"]}


def check(rec, lines):
    return {"qap": qap, "tsp": tsp, "colour": colour, "maxcut": maxcut}[rec["test"]](rec, lines)


if __name__ == "__main__":
    C.run("instances", check)
