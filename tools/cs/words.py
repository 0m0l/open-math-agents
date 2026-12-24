"""Word lists: a set of words, every pair (or triple) of which must pass one test.

    python3 -I words.py records/<problem id>.json <answer file>

The record's "test" says which (see README.md for the file format of each):
  hamming     words over {0..q-1} of one length n, pairwise Hamming distance >= d (optionally every word of weight w)
  zchannel    binary words, for x != y: max(#{x=1,y=0}, #{x=0,y=1}) >= 2 (one asymmetric error corrected)
  deletion1   binary words of length n whose sets of one-symbol deletions are pairwise disjoint
  trifferent  ternary words, any three distinct words take three different values in some coordinate
  cyclepower  words in Z_q^d, no two distinct words adjacent in the strong product of d q-cycles
              (adjacent: every coordinate differs by 0 or +-1 mod q)
  subspace    3-dimensional subspaces of GF(2)^7 given by a 3x7 basis, pairwise intersection of dimension <= 1
The value is the number of words; "cells" give, for each word length (and distance), the size to beat.
"""
import importlib.util
import os
import re

_spec = importlib.util.spec_from_file_location(
    "_cs_common", os.path.join(os.path.dirname(os.path.realpath(__file__)), "_common.py"))
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)
Refuse, short = C.Refuse, C.short


def read_words(rec, lines, q):
    """Words as strings of digits 0..q-1, one per line, all distinct, all of one length."""
    maxw = rec["max_words"]
    if len(lines) > maxw:
        raise Refuse("%d words: more than the limit of %d for this problem" % (len(lines), maxw))
    pat = re.compile("[0-%d]+" % (q - 1))
    words, seen, n = [], {}, None
    for no, line in lines:
        if not pat.fullmatch(line):
            raise Refuse("line %d: %s is not a word over the symbols 0..%d (no spaces)" % (no, short(line), q - 1))
        if n is None:
            n = len(line)
        elif len(line) != n:
            raise Refuse("line %d: word of length %d, the first word has length %d" % (no, len(line), n))
        if line in seen:
            raise Refuse("line %d repeats the word of line %d" % (no, seen[line]))
        seen[line] = no
        words.append((no, line))
    return words, n


def cells_for(rec, n):
    cs = [c for c in rec["cells"] if c["n"] == n]
    if not cs:
        raise Refuse("word length %d is not one this problem offers (offered: %s)"
                     % (n, ", ".join(sorted({str(c["n"]) for c in rec["cells"]}))))
    return cs


def verdict_from_cells(rec, count, cells, extra):
    """The best cell the code improves, if any."""
    good = [c for c in cells if count > c["beat"]]
    det = dict(extra)
    if good:
        c = max(good, key=lambda c: count - c["beat"])
        det["cell"] = c
        return {"value": count, "improved": True, "details": det,
                "reason": "valid; %d words, the record for %s is %d" % (count, cell_name(c), c["beat"])}
    det["cells"] = cells
    return {"value": count, "improved": False, "details": det,
            "reason": "no improvement: valid, %d words, not more than %s" % (
                count, " / ".join("%d for %s" % (c["beat"], cell_name(c)) for c in cells))}


def cell_name(c):
    return ", ".join("%s=%s" % (k, c[k]) for k in sorted(c) if k != "beat")


def t_hamming(rec, lines):
    q = rec["q"]
    words, n = read_words(rec, lines, q)
    cells = cells_for(rec, n)
    w = rec.get("weight")
    if w is not None:
        for no, s in words:
            if s.count("1") != w:
                raise Refuse("line %d: word of weight %d, every word must have weight %d" % (no, s.count("1"), w))
    if q == 2:
        enc = [int(s, 2) for _, s in words]
        dist = lambda x, y: (x ^ y).bit_count()
    else:  # one bit per (position, symbol): two words agree where their masks meet
        enc = [sum(1 << (i * q + int(ch)) for i, ch in enumerate(s)) for _, s in words]
        dist = lambda x, y: n - (x & y).bit_count()
    need = min(c["d"] for c in cells)
    best, pair = n + 1, None
    for i in range(1, len(enc)):
        x = enc[i]
        for j in range(i):
            dd = dist(x, enc[j])
            if dd < best:
                best, pair = dd, (j, i)
                if dd < need:
                    raise Refuse("the words of lines %d and %d are at distance %d, less than %d"
                                 % (words[j][0], words[i][0], dd, need), min_distance_found=dd)
    if len(enc) == 1:
        best = n
    cells = [c for c in cells if c["d"] <= best]
    return verdict_from_cells(rec, len(enc), cells, {"length": n, "min_distance": best})


def t_zchannel(rec, lines):
    words, n = read_words(rec, lines, 2)
    cells = cells_for(rec, n)
    enc = [int(s, 2) for _, s in words]
    full = (1 << n) - 1
    for i in range(1, len(enc)):
        x, xn = enc[i], enc[i] ^ full
        for j in range(i):
            y = enc[j]
            a, b = (x & (y ^ full)).bit_count(), (y & xn).bit_count()
            if max(a, b) < 2:
                raise Refuse("the words of lines %d and %d are confusable on the Z-channel "
                             "(max(N(x,y),N(y,x)) = %d < 2)" % (words[j][0], words[i][0], max(a, b)))
    return verdict_from_cells(rec, len(enc), cells, {"length": n})


def t_deletion1(rec, lines):
    words, n = read_words(rec, lines, 2)
    cells = cells_for(rec, n)
    owner = {}
    for no, s in words:
        for i in range(n):
            t = s[:i] + s[i + 1:]
            o = owner.setdefault(t, no)
            if o != no:
                raise Refuse("deleting one symbol from the words of lines %d and %d gives the same word %s"
                             % (o, no, t))
    return verdict_from_cells(rec, len(words), cells, {"length": n})


def t_trifferent(rec, lines):
    words, n = read_words(rec, lines, 3)
    cells = cells_for(rec, n)
    # masks of the positions holding 0, 1, 2
    m = [[sum(1 << i for i, ch in enumerate(s) if ch == v) for v in "012"] for _, s in words]
    N = len(m)
    for a in range(N):
        xa = m[a]
        for b in range(a + 1, N):
            xb = m[b]
            # where a and b differ, the third word must hold the remaining symbol
            n0 = (xa[1] & xb[2]) | (xa[2] & xb[1])
            n1 = (xa[0] & xb[2]) | (xa[2] & xb[0])
            n2 = (xa[0] & xb[1]) | (xa[1] & xb[0])
            for c in range(b + 1, N):
                z = m[c]
                if not ((n0 & z[0]) | (n1 & z[1]) | (n2 & z[2])):
                    raise Refuse("the words of lines %d, %d and %d take three different values in no coordinate"
                                 % (words[a][0], words[b][0], words[c][0]))
    return verdict_from_cells(rec, N, cells, {"length": n})


def t_cyclepower(rec, lines):
    q = rec["q"]
    words, d = read_words(rec, lines, q)
    if d > rec["max_dim"]:
        raise Refuse("dimension %d: this checker takes at most %d coordinates" % (d, rec["max_dim"]))
    if "cells" in rec:
        cells = cells_for(rec, d)
    N = len(words)
    # each word as d bytes, position i holding i*q + symbol, so one translation table shifts every coordinate
    code = [bytes(i * q + int(ch) for i, ch in enumerate(s)) for _, s in words]
    where = {c: words[k][0] for k, c in enumerate(code)}
    big = b"".join(code)
    split = re.compile(b".{%d}" % d, re.S)
    from itertools import product
    for delta in product((-1, 0, 1), repeat=d):
        nz = [x for x in delta if x]
        if not nz or nz[0] < 0:  # x + delta = y  <=>  y - delta = x: half of the shifts suffice
            continue
        table = bytearray(range(256))
        for i, s in enumerate(delta):
            for v in range(q):
                table[i * q + v] = i * q + (v + s) % q
        moved = split.findall(big.translate(bytes(table)))
        if not where.keys().isdisjoint(moved):
            k = next(k for k, c in enumerate(moved) if c in where)
            raise Refuse("the words of lines %d and %d are adjacent (every coordinate differs by 0 or +-1 mod %d)"
                         % (words[k][0], where[moved[k]], q))
    if "capacity" in rec:  # |S|^root > base^d, i.e. |S|^(1/d) > base^(1/root)
        cap = rec["capacity"]
        ok = N ** cap["root"] > cap["base"] ** d
        det = {"dimension": d, "test": "%d^%d > %d^%d" % (N, cap["root"], cap["base"], d)}
        if ok:
            return {"value": N, "improved": True, "details": det,
                    "reason": "valid; %d^%d > %d^%d, so the capacity exceeds %d^(1/%d)"
                              % (N, cap["root"], cap["base"], d, cap["base"], cap["root"])}
        return {"value": N, "improved": False, "details": det,
                "reason": "no improvement: valid, but %d^%d <= %d^%d" % (N, cap["root"], cap["base"], d)}
    return verdict_from_cells(rec, N, cells, {"dimension": d})


def t_subspace(rec, lines):
    n, k = rec["n"], rec["k"]
    if k != 3:
        raise SystemExit("record: only k = 3 is implemented")
    if len(lines) > rec["max_words"]:
        raise Refuse("%d subspaces: more than the limit of %d" % (len(lines), rec["max_words"]))
    pat = re.compile("[01]{%d}" % n)
    owner = {}
    count = 0
    for no, line in lines:
        rows = line.split()
        if len(rows) != k or not all(pat.fullmatch(r) for r in rows):
            raise Refuse("line %d: expected %d rows of %d bits separated by spaces" % (no, k, n))
        a, b, c = (int(r, 2) for r in rows)
        pts = {a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c}
        if len(pts) != 7 or 0 in pts:
            raise Refuse("line %d: the three rows are not linearly independent over GF(2)" % no)
        pts = sorted(pts)
        for i in range(7):
            for j in range(i + 1, 7):
                o = owner.setdefault((pts[i], pts[j]), no)
                if o != no:
                    raise Refuse("the subspaces of lines %d and %d meet in a subspace of dimension >= 2" % (o, no))
        count += 1
    return verdict_from_cells(rec, count, rec["cells"], {"length": n})


TESTS = {"hamming": t_hamming, "zchannel": t_zchannel, "deletion1": t_deletion1, "trifferent": t_trifferent,
         "cyclepower": t_cyclepower, "subspace": t_subspace}


def check(rec, lines):
    return TESTS[rec["test"]](rec, lines)


if __name__ == "__main__":
    C.run("words", check)
