"""Qubit stabilizer codes [[n,k,d]]: exact check of the distance.

    python3 -I qcodes.py records/<problem id>.json <answer file>

File: first line `stabilizer n k`, then n-k lines, one stabilizer generator each, written as n letters I, X, Y, Z.
Checked: every pair of generators commutes (symplectic product 0), the generators are independent over GF(2)
(rank n-k), and no Pauli operator of weight 1..t-1 (t = the record's target, else record + 1) commutes with every generator unless it is in
the stabilizer group (degenerate codes are allowed). Every Pauli E of weight <= t-1 is E1*E2 with E1 of weight
<= ceil((t-1)/2), E2 of weight <= floor((t-1)/2) on other qubits; E commutes with all generators iff the syndromes
of E1 and E2 are equal, so the checker lists the syndromes of all E2 and looks up every E1 (meet in the middle).
Value: the exact distance d if d < t, else t ("at least t").
"""
import importlib.util
import itertools
import os

_spec = importlib.util.spec_from_file_location(
    "_cs_common", os.path.join(os.path.dirname(os.path.realpath(__file__)), "_common.py"))
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)
Refuse, short = C.Refuse, C.short

XZ = {"I": (0, 0), "X": (1, 0), "Z": (0, 1), "Y": (1, 1)}


def check(rec, lines):
    n, k = rec["n"], rec["k"]
    t = rec.get("target", rec["record"] + 1)  # fixed in the record: a recorded answer does not lower the bar
    no, head = lines[0]
    toks = head.split()
    if len(toks) != 3 or toks[0] != "stabilizer":
        raise Refuse("line %d: the first line must be `stabilizer n k`, found %s" % (no, short(head)))
    hn, hk = (C.parse_int(x, no, 0, 10 ** 6) for x in toks[1:])
    if (hn, hk) != (n, k):
        raise Refuse("line %d: this problem asks for n=%d k=%d, the file says n=%d k=%d" % (no, n, k, hn, hk))
    if len(lines) - 1 != n - k:
        raise Refuse("%d generators after the header, %d expected (n - k)" % (len(lines) - 1, n - k))
    gens = []
    for no, line in lines[1:]:
        if len(line) != n or any(ch not in XZ for ch in line):
            raise Refuse("line %d: %s is not %d letters I, X, Y, Z" % (no, short(line), n))
        x = sum(XZ[ch][0] << i for i, ch in enumerate(line))
        z = sum(XZ[ch][1] << i for i, ch in enumerate(line))
        gens.append((no, x, z))
    for (n1, x1, z1), (n2, x2, z2) in itertools.combinations(gens, 2):
        if ((x1 & z2) ^ (z1 & x2)).bit_count() & 1:
            raise Refuse("generators of lines %d and %d anticommute" % (n1, n2))
    # independence, and a reduced basis of the stabilizer group (vectors x | z << n)
    basis = {}  # leading bit -> vector

    def reduce(v):
        while v:
            hb = v.bit_length() - 1
            if hb not in basis:
                return v
            v ^= basis[hb]
        return 0
    for no, x, z in gens:
        v = reduce(x | (z << n))
        if not v:
            raise Refuse("generator of line %d is a product of the earlier ones (rank below n - k)" % no)
        basis[v.bit_length() - 1] = v
    # syndrome of the single-qubit Paulis
    single = []
    for q in range(n):
        for P, (px, pz) in (("X", (1, 0)), ("Z", (0, 1)), ("Y", (1, 1))):
            s = 0
            for j, (_, x, z) in enumerate(gens):
                if ((px * ((z >> q) & 1)) ^ (pz * ((x >> q) & 1))):
                    s |= 1 << j
            single.append((q, P, s, (px << q) | ((pz << q) << n)))
    a, b = (t) // 2, (t - 1) // 2  # weights of E1 and E2: a + b = t - 1
    by_q = [single[3 * q: 3 * q + 3] for q in range(n)]

    def paulis(maxw):
        """(syndrome, vector) for every Pauli of weight 0..maxw."""
        out = [(0, 0)]
        for w in range(1, maxw + 1):
            for qs in itertools.combinations(range(n), w):
                for ch in itertools.product(*(by_q[q] for q in qs)):
                    s = v = 0
                    for (_, _, ss, vv) in ch:
                        s ^= ss
                        v |= vv
                    out.append((s, v))
        return out
    if sum(__import__("math").comb(n, w) * 3 ** w for w in range(a + 1)) > rec["max_paulis"]:
        raise Refuse("not certified within the limits (too many Paulis to list); a person reads this answer")
    table = {}
    for s, v in paulis(b):
        table.setdefault(s, []).append(v)
    mask = (1 << n) - 1
    best = None
    for s, v in paulis(a):
        for u in table.get(s, ()):
            e = v ^ u
            if not e:
                continue
            w = ((e | (e >> n)) & mask).bit_count()
            if w < t and (best is None or w < best[0]) and reduce(e):
                best = (w, e)
    det = {}
    if best:
        w, e = best
        txt = "".join("IXZY"[((e >> i) & 1) | (((e >> (n + i)) & 1) << 1)] for i in range(n))
        det["minimum_distance"] = w
        return {"value": w, "improved": False, "details": det,
                "reason": "distance is %d, below %d: the Pauli %s commutes with every generator and is not in the "
                          "stabilizer group" % (w, t, txt)}
    det["minimum_distance_at_least"] = t
    return {"value": t, "improved": t > rec["record"], "details": det,
            "reason": ("valid: " if t > rec["record"] else "no improvement: ") + "%d commuting independent generators, and every Pauli of weight 1..%d that commutes "
                      "with them lies in the stabilizer group" % (n - k, t - 1)}


if __name__ == "__main__":
    C.run("qcodes", check)
