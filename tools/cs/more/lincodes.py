"""Linear codes over GF(2), GF(3), GF(4): exact minimum distance of a generator matrix.

    python3 -I lincodes.py records/<problem id>.json <answer file>

File: first line `code q n k`, then k lines of n symbols 0..q-1 with nothing between them (one row of the generator
matrix each). GF(4) = {0, 1, 2, 3} with 2 = w, 3 = w^2 = w + 1 (the integer's bits are the coefficients of 1 and w).
The rows must be independent (rank k). The minimum distance is decided exactly by the Brouwer-Zimmermann method:
the checker finds m >= 1 pairwise disjoint information sets; a nonzero codeword of weight < t has at most
floor((t-1)/m) nonzero symbols on one of them, and is the combination of that many rows of the matching systematic
matrix, so enumerating those combinations (meet in the middle, exact integer bit operations) finds every codeword of
weight < t. The value is the exact minimum distance d if d < t, else t ("at least t"), where t = record + 1.
Option "selfdual": the code must equal its dual (n = 2k, every pair of rows orthogonal) and be singly even
(some row of weight 2 mod 4; for a self-orthogonal binary code that is the same as some codeword of weight 2 mod 4).
If the enumeration would exceed the record's max_pairs, the answer is refused as "not certified within the limits":
that is a limit of this checker, not a proof that the code is bad; a person then reads it.
"""
import importlib.util
import itertools
import os
import random

_spec = importlib.util.spec_from_file_location(
    "_cs_common", os.path.join(os.path.dirname(os.path.realpath(__file__)), "_common.py"))
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)
Refuse, short = C.Refuse, C.short


def field(q):
    if q in (2, 3):
        add = [[(a + b) % q for b in range(q)] for a in range(q)]
        mul = [[(a * b) % q for b in range(q)] for a in range(q)]
    elif q == 4:
        add = [[a ^ b for b in range(4)] for a in range(4)]

        def m(a, b):  # polynomials in w over GF(2), mod w^2 + w + 1
            r = 0
            for i in range(2):
                if (b >> i) & 1:
                    r ^= a << i
            if r & 4:
                r ^= 0b111
            return r
        mul = [[m(a, b) for b in range(4)] for a in range(4)]
    else:
        raise SystemExit("record: unsupported field size %r" % q)
    inv = [None] + [next(b for b in range(1, q) if mul[a][b] == 1) for a in range(1, q)]
    neg = [next(b for b in range(q) if add[a][b] == 0) for a in range(q)]
    return add, mul, inv, neg


def rref(rows, cols, F):
    """Row reduce (a copy of) rows using pivot columns taken from cols in order; returns (pivots, reduced rows)."""
    add, mul, inv, neg = F
    R = [list(r) for r in rows]
    piv, r0 = [], 0
    for c in cols:
        if r0 == len(R):
            break
        p = next((i for i in range(r0, len(R)) if R[i][c]), None)
        if p is None:
            continue
        R[r0], R[p] = R[p], R[r0]
        s = inv[R[r0][c]]
        R[r0] = [mul[s][x] for x in R[r0]]
        for i in range(len(R)):
            if i != r0 and R[i][c]:
                f = neg[R[i][c]]
                R[i] = [add[x][mul[f][y]] for x, y in zip(R[i], R[r0])]
        piv.append(c)
        r0 += 1
    return piv, R


def info_sets(G, n, k, F, tries):
    best = []
    rnd = random.Random(12345)
    orders = [list(range(n)), list(range(n - 1, -1, -1))]
    for _ in range(tries):
        o = list(range(n))
        rnd.shuffle(o)
        orders.append(o)
    for o in orders:
        rest, sets = list(o), []
        while len(rest) >= k:
            piv, _ = rref(G, rest, F)
            if len(piv) < k:
                break
            sets.append(piv)
            ps = set(piv)
            rest = [c for c in rest if c not in ps]
        if len(sets) > len(best):
            best = sets
        if len(best) * k > n - k:  # cannot do better than floor(n/k)
            break
    return best


def pack(row, q, n):
    if q == 2:
        return sum(1 << i for i, x in enumerate(row) if x)
    lo = sum(1 << i for i, x in enumerate(row) if x & 1) if q == 4 else sum(1 << i for i, x in enumerate(row) if x == 1)
    hi = sum(1 << i for i, x in enumerate(row) if x & 2) if q == 4 else sum(1 << i for i, x in enumerate(row) if x == 2)
    return lo | (hi << n)


def ops(q, n):
    mask = (1 << n) - 1
    if q == 2:
        return (lambda x, y: x ^ y), [lambda v: v], (lambda v: v.bit_count())
    wt = lambda v: ((v | (v >> n)) & mask).bit_count()
    if q == 4:
        def sw(v):  # times w: (lo, hi) -> (hi, lo ^ hi)
            lo, hi = v & mask, v >> n
            return hi | ((lo ^ hi) << n)

        def sw2(v):  # times w^2: (lo, hi) -> (lo ^ hi, lo)
            lo, hi = v & mask, v >> n
            return (lo ^ hi) | (lo << n)
        return (lambda x, y: x ^ y), [lambda v: v, sw, sw2], wt

    def add3(x, y):
        a1, a2, b1, b2 = x & mask, x >> n, y & mask, y >> n
        t = (a1 | b2) ^ (a2 | b1)
        return ((a2 | b2) ^ t) | (((a1 | b1) ^ t) << n)
    return add3, [lambda v: v, lambda v: (v >> n) | ((v & mask) << n)], wt


def half(vecs, w, add, scal, normalized):
    """by[c] = [(vector, coefficient tuple)] for combinations of exactly c of vecs with nonzero scalars (c <= w);
    normalized: the first nonzero scalar is 1."""
    by = [[] for _ in range(w + 1)]
    by[0].append((0, ()))

    def rec(start, c, v, coef):
        for i in range(start, len(vecs)):
            for si, s in enumerate(scal):
                if normalized and c == 0 and si:
                    continue
                nv = add(v, s(vecs[i]))
                nc = coef + ((i, si + 1),)
                by[c + 1].append((nv, nc))
                if c + 1 < w:
                    rec(i + 1, c + 1, nv, nc)
    if w:
        rec(0, 0, 0, ())
    return by


def check(rec, lines):
    q, n, k = rec["q"], rec["n"], rec["k"]
    t = rec.get("target", rec["record"] + 1)  # every codeword of weight below t is looked for
    no, head = lines[0]
    toks = head.split()
    if len(toks) != 4 or toks[0] != "code":
        raise Refuse("line %d: the first line must be `code q n k`, found %s" % (no, short(head)))
    hq, hn, hk = (C.parse_int(x, no, 0, 10 ** 6) for x in toks[1:])
    if (hq, hn, hk) != (q, n, k):
        raise Refuse("line %d: this problem asks for a code with q=%d n=%d k=%d, the file says q=%d n=%d k=%d"
                     % (no, q, n, k, hq, hn, hk))
    if len(lines) - 1 != k:
        raise Refuse("%d matrix rows after the header, %d expected" % (len(lines) - 1, k))
    G = []
    for no, line in lines[1:]:
        if len(line) != n or any(ch not in "0123"[:q] for ch in line):
            raise Refuse("line %d: %s is not a row of %d symbols 0..%d" % (no, short(line), n, q - 1))
        G.append([ord(ch) - 48 for ch in line])
    F = field(q)
    add_t, mul_t = F[0], F[1]
    piv, _ = rref(G, range(n), F)
    if len(piv) < k:
        raise Refuse("the rows are not independent: rank %d, k = %d" % (len(piv), k))
    det = {}
    if rec.get("selfdual"):
        for i in range(k):
            for j in range(i, k):
                if sum(a * b for a, b in zip(G[i], G[j])) % 2:
                    raise Refuse("not self-dual: rows %d and %d are not orthogonal" % (i + 1, j + 1))
        if not any(sum(r) % 4 == 2 for r in G):
            raise Refuse("not singly even: every row has weight 0 mod 4, so the code is doubly even")
        det["singly_even"] = True
    sets = info_sets(G, n, k, F, rec.get("tries", 200))
    m = len(sets)
    w = (t - 1) // m
    add, scal, wt = ops(q, n)
    h = k // 2
    # cost estimate: pairs enumerated per information set
    from math import comb
    sz = lambda r, c: comb(r, c) * (q - 1) ** c
    pairs = m * sum(sz(k, c) // (q - 1 if c else 1) for c in range(1, w + 1))
    det.update(information_sets=m, enumerated_weight=w, codewords_enumerated=pairs)
    if pairs > rec["max_pairs"]:
        raise Refuse("not certified within the limits: %d disjoint information sets found, so %d combinations "
                     "would be needed (limit %d); a person reads this answer" % (m, pairs, rec["max_pairs"]), **det)
    best, where = None, None
    for I in sets:
        _, R = rref(G, I, F)  # systematic on I: row i has its pivot at I[i]
        vec = [pack(r, q, n) for r in R]
        A = half(vec[:h], w, add, scal, True)
        B = half(vec[h:], w, add, scal, False)
        Bn = half(vec[h:], w, add, scal, True)
        for a in range(0, w + 1):
            for b in range(0, w + 1 - a):
                if a + b == 0:
                    continue
                left = A[a]
                right = B[b] if a else Bn[b]
                for x, cx in left:
                    for y, cy in right:
                        v = wt(add(x, y))
                        if v < t and (best is None or v < best):
                            best, where = v, (cx, cy, h)
    if best is not None:
        cx, cy, h = where
        comb_txt = ", ".join("%d*row%d" % (s, i + 1) for i, s in cx) + (", " if cx and cy else "") + \
            ", ".join("%d*row%d" % (s, h + i + 1) for i, s in cy)
        det["minimum_distance"] = best
        return {"value": best, "improved": False, "details": det,
                "reason": "minimum distance is %d, below %d: a codeword of weight %d is a combination of the "
                          "systematic rows (%s) on one information set" % (best, t, best, comb_txt)}
    det["minimum_distance_at_least"] = t
    return {"value": t, "improved": t > rec["record"], "details": det,
            "reason": ("valid: " if t > rec["record"] else "no improvement: ") + "rank %d and no nonzero codeword of weight below %d (exhaustive over %d disjoint "
                      "information sets)" % (k, t, m)}


if __name__ == "__main__":
    C.run("lincodes", check)
