"""Word lists (words.py): known objects, wrong ones off by one element, duplicates, malformed and huge files."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
from harness import expect, record, lines, known, done  # noqa: E402

W = "words"
J = "\n".join

# 1. known objects: equal to today's record -> refused as no improvement (value = the record)
for pid, f, n in (("cwcode-18-6-5", "cw18.words", 69), ("cwcode-27-8-5", "cw27.words", 31),
                  ("binarycode-a-18-6", "qr18_512.words", 512), ("miplib-sorrell7", "sorrell7_198.words", 198),
                  ("trifferent-codes-length-10", "triff_n10_M31.words", 31),
                  ("single-deletion-code-n12", "vt0_12.words", 316),
                  ("odd-cycle-power-independence", "c7_d4_108.words", 108),
                  ("shannon-capacity-c9-lower", "c9_d3_81.words", 81)):
    expect("record-equal %s (%s)" % (pid, f), W, pid, known(f), value=n, reason="no improvement")
# smaller known values -> no improvement
for pid, f, n in (("binarycode-a-25-12", "had25_48.words", 48), ("binarycode-a-22-10", "had22_48.words", 48),
                  ("binarycode-a-21-10", "had21_24.words", 24), ("quaternary-code-a4-6-3", "hexacode_64.words", 64),
                  ("ternarycode-a3-7-3", "ternary_lex_7_3.words", 72),
                  ("odd-cycle-power-independence", "c7_d5_337.words", 337),
                  ("shannon-capacity-c9-lower", "c9_d6_4096.words", 4096),
                  ("trifferent-codes-length-10", "triff_n10_M30.words", 30),
                  ("subspace-code-a2-7-4-3", "subspace_greedy.words", 237)):
    expect("smaller known %s (%s)" % (pid, f), W, pid, known(f), value=n, reason="no improvement")
expect("C7^6 is not offered (only the statement's C7^4, C7^5)", W, "odd-cycle-power-independence",
       known("c7_d6_1089.words"), reason="at most 5 coordinates")
expect("trifferent length 17 is not offered", W, "trifferent-codes-length-10", known("triff_n17_M109.words"),
       reason="length 17 is not one")
expect("trifferent length 16 is not offered", W, "trifferent-codes-length-10", known("triff_n16_M108.words"),
       reason="length 16 is not one")

# 2. the accepting path: the same objects against a record lowered by one
for pid, f, n in (("cwcode-18-6-5", "cw18.words", 69), ("binarycode-a-18-6", "qr18_512.words", 512),
                  ("miplib-sorrell7", "sorrell7_198.words", 198), ("single-deletion-code-n12", "vt0_12.words", 316),
                  ("subspace-code-a2-7-4-3", "subspace_greedy.words", 237),
                  ("ternarycode-a3-7-3", "ternary_lex_7_3.words", 72)):
    r = record(pid)
    r["cells"] = [dict(c, beat=n - 1) for c in r["cells"]]
    expect("accepted vs lowered record %s" % pid, W, r, known(f), verdict="accepted", value=n)
r = record("trifferent-codes-length-10")
r["cells"] = [dict(c, beat=29) if c["n"] == 10 else c for c in r["cells"]]
expect("accepted vs lowered record trifferent n=10", W, r, known("triff_n10_M30.words"), verdict="accepted", value=30)
r = record("odd-cycle-power-independence")
r["cells"] = [dict(c, beat=107) if c["n"] == 4 else c for c in r["cells"]]
expect("accepted vs lowered record C7^4", W, r, known("c7_d4_108.words"), verdict="accepted", value=108)
r = record("quaternary-code-a4-6-3")
r["cells"] = r["cells"] + [{"n": 6, "d": 4, "beat": 63}]
expect("quaternary: the d=4 cell is used when the distance allows", W, r, known("hexacode_64.words"),
       verdict="accepted", value=64, reason="d=4")
r = record("shannon-capacity-c9-lower", capacity={"base": 80, "root": 3})
expect("accepted vs lowered capacity 80^(1/3) (81^3 > 80^3)", W, r, known("c9_d3_81.words"), verdict="accepted")

# 3. wrong objects, off by one element
cw = lines("cw18.words")
w0 = cw[0]
i, j = w0.index("1"), w0.index("0")
moved = list(w0); moved[i], moved[j] = "0", "1"
expect("cw18: one word with a 1 moved (distance 2 to another)", W, "cwcode-18-6-5", J([w0, "".join(moved)] + cw[2:]),
       reason="distance 2")
flip = "1" + w0[1:] if w0[0] == "0" else "0" + w0[1:]
expect("cw18: one bit flipped (weight 4 or 6)", W, "cwcode-18-6-5", J([flip] + cw[1:]), reason="weight")
qr = lines("qr18_512.words")
f1 = qr[5][:3] + ("1" if qr[5][3] == "0" else "0") + qr[5][4:]
expect("QR [18,9,6]: one bit of one word flipped", W, "binarycode-a-18-6", J(qr[:5] + [f1] + qr[6:]),
       reason="distance 5")
expect("QR [18,9,6]: 513th word (a word at distance 1 from a codeword)", W, "binarycode-a-18-6", J(qr + [f1]),
       reason="less than 6")
expect("QR [18,9,6]: a word repeated", W, "binarycode-a-18-6", J(qr + [qr[7]]), reason="repeats the word")
s7 = lines("sorrell7_198.words")
x = next(w for w in s7 if w.count("1") >= 2)
k = x.index("1")
y = x[:k] + "0" + x[k + 1:]
assert y not in s7
expect("sorrell7: a word replaced by one with a 1 turned to 0", W, "miplib-sorrell7",
       J([x, y] + [w for w in s7 if w != x][1:]), reason="Z-channel")
vt = lines("vt0_12.words")
c = vt[10]
nw = c[1:] + ("0" if c[0] == "1" else "1")
assert nw not in vt
expect("VT_0(12): one word replaced by a word sharing a deletion", W, "single-deletion-code-n12",
       J(vt[:3] + [nw] + vt[4:]), reason="gives the same word")
tr = lines("triff_n10_M30.words")
a, b = tr[0], tr[1]
p = next(i for i in range(10) if a[i] != b[i])
z = a[:p] + b[p] + a[p + 1:]
expect("trifferent n=10: third word agreeing with one of two words everywhere", W, "trifferent-codes-length-10",
       J([a, b, z] + tr[3:]), reason="three different values")
c7 = lines("c7_d4_108.words")
nb = c7[0][:3] + str((int(c7[0][3]) + 1) % 7)
expect("C7^4: one word replaced by a neighbour of another", W, "odd-cycle-power-independence",
       J([c7[0]] + [nb if nb not in c7 else c7[0]] + c7[2:]), reason="adjacent")
c9 = lines("c9_d3_81.words")
nb = str((int(c9[5][0]) + 8) % 9) + str((int(c9[5][1]) + 1) % 9) + c9[5][2]
expect("C9^3: an 82nd word adjacent to one of the 81", W, "shannon-capacity-c9-lower", J(c9 + [nb]), reason="adjacent")
hx = lines("hexacode_64.words")
h2 = hx[3][:-1] + str((int(hx[3][-1]) + 1) % 4)
expect("hexacode: a word at distance 1 from another", W, "quaternary-code-a4-6-3",
       J([hx[3], h2 if h2 not in hx else hx[3]] + hx[4:]), reason="distance 1")
sb = lines("subspace_greedy.words")
r0 = sb[0].split()
other = next(v for v in range(1, 128) if v not in {int(r0[0], 2), int(r0[1], 2), int(r0[2], 2),
                                                     int(r0[0], 2) ^ int(r0[1], 2), int(r0[0], 2) ^ int(r0[2], 2),
                                                     int(r0[1], 2) ^ int(r0[2], 2),
                                                     int(r0[0], 2) ^ int(r0[1], 2) ^ int(r0[2], 2)})
expect("subspaces: a new one sharing a plane with another", W, "subspace-code-a2-7-4-3",
       J(sb + [" ".join([r0[0], r0[1], format(other, "07b")])]), reason="dimension >= 2")
expect("subspaces: dependent rows", W, "subspace-code-a2-7-4-3", J(sb[:3] + ["1000000 0100000 1100000"]),
       reason="not linearly independent")

# 4. malformed files
expect("symbol 2 in a binary word", W, "binarycode-a-18-6", J(qr[:3] + ["2" + qr[3][1:]]), reason="not a word")
expect("words of two lengths", W, "binarycode-a-18-6", J(qr[:3] + [qr[3] + "0"]), reason="length")
expect("spaces inside a word", W, "binarycode-a-18-6", J(qr[:3] + [qr[3][:9] + " " + qr[3][9:]]), reason="not a word")
expect("length not offered", W, "binarycode-a-18-6", J(w[:17] for w in qr[:20]), reason="not one this problem")
expect("only comments", W, "binarycode-a-18-6", "# nothing\n#\n\n", reason="no data line")
expect("empty file", W, "binarycode-a-18-6", "", reason="empty")
expect("C9 dimension 8 (left out)", W, "shannon-capacity-c9-lower", "00000000\n", reason="at most 7")
expect("too many words (cap)", W, "trifferent-codes-length-10", J(format(i, "b").zfill(10).replace("1", "2")[:10]
                                                                   for i in range(401)), reason="more than the limit")
expect("subspace line with 2 rows", W, "subspace-code-a2-7-4-3", "1000000 0100000\n", reason="expected 3 rows")
done()
