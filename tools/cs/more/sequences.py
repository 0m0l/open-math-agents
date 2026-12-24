"""Sequences: Costas arrays, permutation supersequences, orientable sequences.

    python3 -I sequences.py records/<problem id>.json <answer file>

record "test":
  costas       one line: the permutation p(1) .. p(n) of 1..n, separated by spaces; the vectors (j - i, p(j) - p(i)),
               i < j, must be pairwise distinct. Value n; accepted when n is one of the record's orders.
  supersequence one line: the sequence over 1..s separated by spaces; it must contain every permutation of 1..s as
               a subsequence. Exact test: with nxt(p, x) the position after the first x at or after p, the worst
               greedy end over the orderings of a set T is f(T) = max over x in T of nxt(f(T - x), x) (nxt is
               monotone in p), computed for all 2^s sets. Value = length, to be below the record.
  orientable   one line of 0s and 1s (length p, read circularly): the 2p blocks of `order` consecutive symbols read
               forwards and backwards from every position are pairwise distinct. Value p, to be above the record.
"""
import importlib.util
import os

_spec = importlib.util.spec_from_file_location(
    "_cs_common", os.path.join(os.path.dirname(os.path.realpath(__file__)), "_common.py"))
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)
Refuse, short = C.Refuse, C.short


def one_line(lines):
    if len(lines) != 1:
        raise Refuse("the answer must be one data line, found %d" % len(lines))
    return lines[0]


def costas(rec, lines):
    no, line = one_line(lines)
    toks = line.split()
    n = len(toks)
    if n not in rec["orders"]:
        raise Refuse("a permutation of %d numbers; this problem asks for order %s" % (n, rec["orders"]))
    p = [C.parse_int(x, no, 1, n, "entry") for x in toks]
    if len(set(p)) != n:
        raise Refuse("not a permutation of 1..%d: some value repeats" % n)
    seen = {}
    for i in range(n):
        for j in range(i + 1, n):
            v = (j - i, p[j] - p[i])
            if v in seen:
                a, b = seen[v]
                raise Refuse("not a Costas array: positions (%d,%d) and (%d,%d) give the same vector %s"
                             % (a + 1, b + 1, i + 1, j + 1, v))
            seen[v] = (i, j)
    return {"value": n, "improved": True, "reason": "valid Costas array of order %d" % n}


def supersequence(rec, lines):
    no, line = one_line(lines)
    s = rec["symbols"]
    toks = line.split()
    if len(toks) > rec["max_length"]:
        raise Refuse("length %d, more than the limit %d" % (len(toks), rec["max_length"]))
    seq = [C.parse_int(x, no, 1, s, "symbol") for x in toks]
    L = len(seq)
    INF = L + 1
    # nxt[p][x]: 1 + index of the first x at index >= p, or INF
    nxt = [[INF] * (s + 1) for _ in range(L + 2)]
    for p in range(L - 1, -1, -1):
        nxt[p] = list(nxt[p + 1])
        nxt[p][seq[p]] = p + 1
    f = [0] * (1 << s)
    for T in range(1, 1 << s):
        best = 0
        for x in range(s):
            if T >> x & 1:
                pr = f[T ^ (1 << x)]
                v = INF if pr >= INF else nxt[pr][x + 1]
                if v > best:
                    best = v
        f[T] = best
    if f[-1] >= INF:
        # find a missing permutation by walking back the worst choices
        T, perm = (1 << s) - 1, []
        while T:
            for x in range(s):
                if T >> x & 1:
                    pr = f[T ^ (1 << x)]
                    if (INF if pr >= INF else nxt[pr][x + 1]) == f[T]:
                        perm.append(x + 1)
                        T ^= 1 << x
                        break
        raise Refuse("the permutation %s is not a subsequence" % " ".join(map(str, reversed(perm))))
    return {"value": L, "improved": C.improves(L, rec["record"], "below"),
            "reason": None if L >= rec["record"] else "valid: length %d contains all %d! permutations" % (L, s)}


def orientable(rec, lines):
    no, line = one_line(lines)
    m = rec["order"]
    if set(line) - {"0", "1"}:
        raise Refuse("line %d: only the symbols 0 and 1 are allowed" % no)
    p = len(line)
    if p < m:
        raise Refuse("length %d is below the order %d" % (p, m))
    ext = line + line[:m - 1]
    seen = {}
    for i in range(p):
        w = ext[i:i + m]
        for blk, how in ((w, "forwards"), (w[::-1], "backwards")):
            if blk in seen:
                j, h = seen[blk]
                raise Refuse("the block %s read %s at position %d equals the block read %s at position %d"
                             % (blk, how, i, h, j))
            seen[blk] = (i, how)
    return {"value": p, "improved": C.improves(p, rec["record"], "above")}


def check(rec, lines):
    return {"costas": costas, "supersequence": supersequence, "orientable": orientable}[rec["test"]](rec, lines)


if __name__ == "__main__":
    C.run("sequences", check)
