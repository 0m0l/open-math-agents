"""Matrix multiplication: an exact rank-R decomposition of the tensor <m,n,p> over the rationals.

    python3 -I matmul.py records/<problem id>.json <answer file>

File: first line "matmul m n p" (A is m x n, B is n x p); then R lines, one per product:
    a_1 ... a_mn | b_1 ... b_np | c_1 ... c_pm
a: the m x n matrix a[i][j] row by row, b: n x p b[j][k] row by row, c: the p x m matrix c[k][i] row by row (the
convention of the fmm.univ-lille.fr catalogue). Entries are integers or fractions p/q (q > 0), e.g. -3, 1/2, -7/4.
Checked exactly (integers over a common denominator): for all i, i' < m, j, j' < n, k, k' < p,
    sum_r a_r[i][j] * b_r[j'][k] * c_r[k'][i'] = 1 if (j = j', k = k', i = i') else 0,
i.e. trace(A B C) = sum_r (a_r . A)(b_r . B)(c_r . C) for all matrices, so AB[i][k] = sum_r c_r[k][i] (a_r . A)(b_r . B).
The value is R, to be below the record.
"""
import importlib.util
import os
import re
from fractions import Fraction
from math import lcm

_spec = importlib.util.spec_from_file_location(
    "_cs_common", os.path.join(os.path.dirname(os.path.realpath(__file__)), "_common.py"))
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)
Refuse, short = C.Refuse, C.short

NUM = re.compile(r"(-?)(0|[1-9][0-9]{0,19})(?:/([1-9][0-9]{0,19}))?")


def vec(tokens, length, no, part):
    if len(tokens) != length:
        raise Refuse("line %d: part %s has %d entries, it must have %d" % (no, part, len(tokens), length))
    nums, dens = [], []
    for t in tokens:
        mt = NUM.fullmatch(t)
        if not mt or (mt.group(1) and mt.group(2) == "0"):
            raise Refuse("line %d: %s is not an integer or fraction p/q (at most 20 digits each, q > 0)"
                         % (no, short(t)))
        f = Fraction(int(mt.group(1) + mt.group(2)), int(mt.group(3) or 1))
        nums.append(f)
    d = lcm(*(f.denominator for f in nums))
    return [int(f * d) for f in nums], d


def check(rec, lines):
    m, n, p = rec["shape"]
    no, head = lines[0]
    if head.split() != ["matmul", str(m), str(n), str(p)]:
        raise Refuse("line %d: the first line must be 'matmul %d %d %d'" % (no, m, n, p))
    if len(lines) - 1 > rec["max_rank"]:
        raise Refuse("%d products: more than the limit of %d" % (len(lines) - 1, rec["max_rank"]))
    if len(lines) == 1:
        raise Refuse("no product line")
    terms, L = [], 1
    for no, line in lines[1:]:
        parts = line.split("|")
        if len(parts) != 3:
            raise Refuse("line %d: expected three parts separated by '|'" % no)
        a, da = vec(parts[0].split(), m * n, no, "a")
        b, db = vec(parts[1].split(), n * p, no, "b")
        c, dc = vec(parts[2].split(), p * m, no, "c")
        D = da * db * dc
        L = lcm(L, D)
        if L.bit_length() > rec["max_denominator_bits"]:
            raise Refuse("line %d: the common denominator exceeds 2^%d" % (no, rec["max_denominator_bits"]))
        terms.append((no, a, b, c, D))
    R = len(terms)
    # T[(i,j), (j',k), (k',i')] * L, as a flat list
    nb, nc = n * p, p * m
    T = [0] * (m * n * nb * nc)
    for no, a, b, c, D in terms:
        s = L // D
        bs = [(y, v) for y, v in enumerate(b) if v]
        cs = [(z, v) for z, v in enumerate(c) if v]
        for x, va in enumerate(a):
            if not va:
                continue
            va *= s
            for y, vb in bs:
                base = (x * nb + y) * nc
                vab = va * vb
                for z, vc in cs:
                    T[base + z] += vab * vc
    for x in range(m * n):
        i, j = divmod(x, n)
        for y in range(nb):
            j2, k = divmod(y, p)
            base = (x * nb + y) * nc
            for z in range(nc):
                k2, i2 = divmod(z, m)
                want = L if (j == j2 and k == k2 and i == i2) else 0
                if T[base + z] != want:
                    got = Fraction(T[base + z], L)
                    raise Refuse("wrong product: the coefficient of a[%d][%d] b[%d][%d] c[%d][%d] sums to %s, not %d"
                                 % (i, j, j2, k, k2, i2, got, 1 if want else 0), rank=R)
    better = R < rec["record"]
    integral = L == 1
    return {"value": R, "improved": better, "details": {"rank": R, "integer_coefficients": integral},
            "reason": ("valid over %s; rank %d, the record is %d" if better else
                       "no improvement: valid over %s, rank %d, the record is %d")
                      % ("Z" if integral else "Q", R, rec["record"])}


if __name__ == "__main__":
    C.run("matmul", check)
