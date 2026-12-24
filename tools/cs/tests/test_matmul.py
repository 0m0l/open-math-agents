"""Matrix multiplication (matmul.py): the five published schemes, wrong ones off by one coefficient or one product,
rational rescalings, malformed numbers; and the products checked on random matrices with exact fractions."""
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
from harness import expect, record, lines, known, done, COUNT, FAILS  # noqa: E402

M = "matmul"
J = "\n".join
FILES = {"334": "matmul_3x3x4.txt", "344": "matmul_3x4x4.txt", "445": "matmul_4x4x5.txt", "555": "matmul_5x5x5.txt",
         "666": "matmul_6x6x6.txt"}
RANK = {"334": 29, "344": 38, "445": 61, "555": 93, "666": 153}

for s, f in FILES.items():
    pid = "matmul-rank-" + s
    expect("record-equal %s (fmm catalogue, rank %d)" % (pid, RANK[s]), M, pid, known(f), value=RANK[s],
           reason="no improvement: valid over Z")
    expect("accepted vs record + 1: %s" % pid, M, record(pid, record=RANK[s] + 1), known(f), verdict="accepted",
           value=RANK[s])
    head, *T = lines(f)
    a, b, c = T[0].split("|")
    av = a.split()
    k = next(i for i, x in enumerate(av) if x != "0")
    av[k] = str(int(av[k]) + 1)
    expect("%s: one coefficient changed by 1" % pid, M, pid, J([head, " ".join(av) + " |" + b + "|" + c] + T[1:]),
           reason="wrong product")
    expect("%s: one product removed (rank %d)" % (pid, RANK[s] - 1), M, pid, J([head] + T[1:]), reason="wrong product")
    expect("%s: one product repeated" % pid, M, pid, J([head] + T + [T[3]]), reason="wrong product")

# rational rescaling: a_r * 2/3 and c_r * 3/2 is still exact, over Q
head, *T = lines(FILES["334"])
a, b, c = T[0].split("|")
a2 = " ".join(str(Fraction(int(x)) * Fraction(2, 3)) for x in a.split())
c2 = " ".join(str(Fraction(int(x)) * Fraction(3, 2)) for x in c.split())
expect("334: one product rescaled by 2/3 and 3/2 (valid over Q)", M, "matmul-rank-334",
       J([head, a2 + " |" + b + "| " + c2] + T[1:]), value=29, reason="valid over Q")
a3 = " ".join(str(Fraction(int(x)) * Fraction(2, 3)) for x in a.split())
expect("334: rescaled by 2/3 only (wrong)", M, "matmul-rank-334", J([head, a3 + " |" + b + "|" + c] + T[1:]),
       reason="wrong product")
row = T[0]
for name, bad, why in (
        ("1/0", row.replace("0", "1/0", 1), "not an integer or fraction"),
        ("-0", "-0" + row[1:] if row[0] == "0" else row, "not an integer or fraction"),
        ("leading zero 01", "01" + row[1:] if row[0] in "01" else row, "not an integer or fraction"),
        ("decimal 1.5", "1.5" + row[1:], "not an integer or fraction"),
        ("negative denominator 2/-3", "2/-3" + row[1:], "not an integer or fraction"),
        ("21-digit number", "1" * 21 + row[1:], "not an integer or fraction"),
        ("complex 'i'", "i" + row[1:], "not an integer or fraction"),
        ("missing '|'", row.replace("|", " ", 1), "three parts"),
        ("one entry short", row[row.index(" ") + 1:], "entries"),
):
    expect("malformed: " + name, M, "matmul-rank-334", J([head, bad] + T[1:]), reason=why)
expect("malformed: header m n p swapped", M, "matmul-rank-334", J(["matmul 3 4 3"] + T), reason="first line")
expect("malformed: no product", M, "matmul-rank-334", "matmul 3 3 4\n", reason="no product")
expect("too many products (cap mnp)", M, "matmul-rank-334", J([head] + T + T[:8]), reason="more than the limit of 36")
P = [p for p in range(10 ** 9, 10 ** 9 + 2000) if all(p % q for q in range(2, 32000))][:30]
big = J([head] + [" ".join(["1/%d" % P[k]] + ["0"] * 8) + " | " + " ".join(["0"] * 12) + " | " + " ".join(["0"] * 12)
                  for k in range(29)])
expect("denominators whose lcm exceeds 2^512", M, "matmul-rank-334", big, reason="common denominator")

# the published 3x3x4 scheme multiplies random rational matrices exactly (independent of the Brent-equation check)
rnd = random.Random(1)
ok = True
for s in ("334", "445"):
    m, n, p = map(int, s)
    head, *T = lines(FILES[s])
    terms = [[list(map(Fraction, part.split())) for part in t.split("|")] for t in T]
    for trial in range(3):
        A = [[Fraction(rnd.randint(-9, 9), rnd.randint(1, 5)) for _ in range(n)] for _ in range(m)]
        B = [[Fraction(rnd.randint(-9, 9), rnd.randint(1, 5)) for _ in range(p)] for _ in range(n)]
        AB = [[sum(A[i][j] * B[j][k] for j in range(n)) for k in range(p)] for i in range(m)]
        Cm = [[Fraction(0)] * p for _ in range(m)]
        for a, b, c in terms:
            x = sum(a[i * n + j] * A[i][j] for i in range(m) for j in range(n))
            y = sum(b[j * p + k] * B[j][k] for j in range(n) for k in range(p))
            for k in range(p):
                for i in range(m):
                    Cm[i][k] += c[k * m + i] * x * y
        ok = ok and Cm == AB
COUNT[0] += 1
print("%s %-58s" % ("ok  " if ok else "FAIL", "334 and 445 schemes multiply random rational matrices"))
if not ok:
    FAILS.append("random matrices")
done()
