"""Boolean functions, S-boxes, circuits and small covering objects.

    python3 -I boolfn.py records/<problem id>.json <answer file>

record "test":
  boomerang    one line: S(0) .. S(2^n - 1) as decimal integers separated by spaces, a permutation of 0..2^n-1
               (x is the integer whose bit i is coordinate i). BCT(a,b) = #{x : S^-1(S(x)^b) ^ S^-1(S(x^a)^b) = a};
               value = max over a, b nonzero; accepted below the record.
  nonlinearity first line `n` and optionally the word `balanced`; second line the truth table f(0) .. f(2^n - 1) as
               2^n characters 0/1. NL = 2^(n-1) - max_w |W(w)|/2 by the fast Walsh-Hadamard transform (exact
               integers). Accepted when NL beats the record for that n (balanced records when `balanced` is written:
               then f must have exactly 2^(n-1) ones).
  circuit      a straight-line program over the 8 input bits x0..x7 (x0 = least significant bit of the byte):
               lines `name = a AND b`, `name = a XOR b`, `name = a XNOR b` (a, b earlier names or x0..x7; names are
               letters, digits and _), then one line `output y0 y1 ... y7` (y0 = least significant bit of the result).
               Evaluated exactly on all 256 inputs at once (bit-sliced) and compared with the AES S-box computed from
               its definition (inverse in GF(2^8) mod x^8+x^4+x^3+x+1, then the affine map with constant 0x63).
               The inverse S-box is accepted too, and so is the order x0/y0 = most significant bit (NIST's files).
               Value = number of AND gates, accepted below the record.
  saturating   one line per column: r characters 0/1 (a nonzero vector of GF(2)^r), all distinct; every vector of
               GF(2)^r must be 0, a column, or the sum of two columns (covering radius <= 2 of the code whose parity
               check matrix has these columns). Value = number of columns, accepted below the record for that r.
  coveringarray N lines of k characters 0/1: every choice of t columns shows all 2^t patterns in some row.
               Value = N for that k, accepted below the record for k.
"""
import importlib.util
import itertools
import os
import re

_spec = importlib.util.spec_from_file_location(
    "_cs_common", os.path.join(os.path.dirname(os.path.realpath(__file__)), "_common.py"))
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)
Refuse, short = C.Refuse, C.short


def boomerang(rec, lines):
    n = rec["n"]
    N = 1 << n
    if len(lines) != 1:
        raise Refuse("the answer must be one data line, found %d" % len(lines))
    no, line = lines[0]
    toks = line.split()
    if len(toks) != N:
        raise Refuse("%d values, %d expected" % (len(toks), N))
    S = [C.parse_int(x, no, 0, N - 1, "value") for x in toks]
    if len(set(S)) != N:
        raise Refuse("not a permutation: some value repeats")
    Si = [0] * N
    for x, y in enumerate(S):
        Si[y] = x
    # BCT(a,b) = #{x : g(x) = g(x ^ a)} with g(x) = S^-1(S(x) ^ b) ^ x, since the condition reads
    # S^-1(S(x)^b) ^ x = S^-1(S(x^a)^b) ^ (x^a); so count, for each b, the ordered pairs x != y with g(x) = g(y).
    best, arg = 0, None
    for b in range(1, N):
        cls = {}
        for x in range(N):
            cls.setdefault(Si[S[x] ^ b] ^ x, []).append(x)
        cnt = [0] * N
        for xs in cls.values():
            if len(xs) > 1:
                for x in xs:
                    for y in xs:
                        cnt[x ^ y] += 1
        for a in range(1, N):
            if cnt[a] > best:
                best, arg = cnt[a], [a, b]
    return {"value": best, "improved": C.improves(best, rec["record"], "below"),
            "details": {"worst_a_b": arg},
            "reason": None if best >= rec["record"] else "valid permutation with boomerang uniformity %d" % best}


def nonlinearity(rec, lines):
    if len(lines) != 2:
        raise Refuse("two data lines expected: `n [balanced]` and the truth table")
    (no, head), (no2, tt) = lines
    toks = head.split()
    if not toks or len(toks) > 2 or (len(toks) == 2 and toks[1] != "balanced"):
        raise Refuse("line %d: expected `n` or `n balanced`, found %s" % (no, short(head)))
    n = C.parse_int(toks[0], no, 1, 20)
    bal = len(toks) == 2
    table = rec["balanced" if bal else "general"]
    if str(n) not in table:
        raise Refuse("n = %d has no %s record on this page (offered: %s)" % (n, "balanced" if bal else "general",
                                                                           ", ".join(sorted(table))))
    N = 1 << n
    if len(tt) != N or set(tt) - {"0", "1"}:
        raise Refuse("line %d: the truth table must be %d characters 0/1" % (no2, N))
    ones = tt.count("1")
    if bal and ones != N // 2:
        raise Refuse("not balanced: %d ones, %d expected" % (ones, N // 2))
    W = [1 - 2 * (ch == "1") for ch in tt]
    h = 1
    while h < N:
        for i in range(0, N, 2 * h):
            for j in range(i, i + h):
                u, v = W[j], W[j + h]
                W[j], W[j + h] = u + v, u - v
        h *= 2
    mx = max(abs(x) for x in W)
    nl = N // 2 - mx // 2  # mx is even for n >= 1
    beat = table[str(n)]
    return {"value": nl, "improved": nl > beat, "details": {"n": n, "balanced": bal, "beat": beat},
            "reason": ("valid: nonlinearity %d, the %srecord for n = %d is %d" % (nl, "balanced " if bal else "", n,
                                                                                beat)) if nl > beat else
            "no improvement: nonlinearity %d, the %srecord for n = %d is %d" % (nl, "balanced " if bal else "", n,
                                                                              beat)}


def aes_sbox():
    def gmul(a, b):
        p = 0
        for _ in range(8):
            if b & 1:
                p ^= a
            hi = a & 0x80
            a = (a << 1) & 0xFF
            if hi:
                a ^= 0x1B
            b >>= 1
        return p
    inv = [0] * 256
    for a in range(1, 256):
        inv[a] = next(b for b in range(1, 256) if gmul(a, b) == 1)
    out = []
    for x in range(256):
        b = inv[x]
        s = 0x63
        for i in range(8):
            bit = (b >> i ^ b >> ((i + 4) % 8) ^ b >> ((i + 5) % 8) ^ b >> ((i + 6) % 8) ^ b >> ((i + 7) % 8)) & 1
            s ^= bit << i
        out.append(s)
    assert out[0] == 0x63 and out[1] == 0x7C and out[0x53] == 0xED
    return out


NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]{0,31}")


def circuit(rec, lines):
    M = (1 << 256) - 1
    val = {}
    for i in range(8):
        val["x%d" % i] = sum(1 << x for x in range(256) if x >> i & 1)
    ands = 0
    gates = 0
    out = None
    for no, line in lines:
        toks = line.split()
        if toks and toks[0] == "output":
            if out is not None:
                raise Refuse("line %d: a second output line" % no)
            if len(toks) != 9:
                raise Refuse("line %d: `output` must name 8 wires" % no)
            for w in toks[1:]:
                if w not in val:
                    raise Refuse("line %d: output wire %s is not defined" % (no, short(w)))
            out = [val[w] for w in toks[1:]]
            continue
        if out is not None:
            raise Refuse("line %d: nothing may follow the output line" % no)
        if len(toks) != 5 or toks[1] != "=" or toks[3] not in ("AND", "XOR", "XNOR"):
            raise Refuse("line %d: expected `name = a AND|XOR|XNOR b`, found %s" % (no, short(line)))
        name, a, op, b = toks[0], toks[2], toks[3], toks[4]
        if not NAME.fullmatch(name):
            raise Refuse("line %d: bad wire name %s" % (no, short(name)))
        if name in val:
            raise Refuse("line %d: wire %s is defined twice" % (no, short(name)))
        for w in (a, b):
            if w not in val:
                raise Refuse("line %d: wire %s is used before it is defined" % (no, short(w)))
        gates += 1
        if gates > rec["max_gates"]:
            raise Refuse("more than %d gates" % rec["max_gates"])
        if op == "AND":
            ands += 1
            val[name] = val[a] & val[b]
        elif op == "XOR":
            val[name] = val[a] ^ val[b]
        else:
            val[name] = (val[a] ^ val[b]) ^ M
    if out is None:
        raise Refuse("no `output` line")
    sbox = aes_sbox()
    inv = [0] * 256
    for x, y in enumerate(sbox):
        inv[y] = x
    rev = [int(format(x, "08b")[::-1], 2) for x in range(256)]
    got = [sum(((out[i] >> x) & 1) << i for i in range(8)) for x in range(256)]
    # the page counts the S-box or its inverse; x0/y0 least significant (as the page), or most significant (NIST's files)
    reads = {"S-box, x0 = least significant bit": got == sbox,
             "inverse S-box, x0 = least significant bit": got == inv,
             "S-box, x0 = most significant bit": all(rev[got[x]] == sbox[rev[x]] for x in range(256)),
             "inverse S-box, x0 = most significant bit": all(rev[got[x]] == inv[rev[x]] for x in range(256))}
    which = next((k for k, v in reads.items() if v), None)
    if which is None:
        x = next(x for x in range(256) if got[x] != sbox[x])
        raise Refuse("wrong function: input 0x%02x gives 0x%02x, the AES S-box gives 0x%02x (and it is not the inverse "
                     "S-box, nor either of them with x0 = most significant bit)" % (x, got[x], sbox[x]), value=ands)
    return {"value": ands, "improved": C.improves(ands, rec["record"], "below"), "details": {"gates": gates, "computes": which},
            "reason": None if ands >= rec["record"] else "valid: computes the %s with %d AND gates" % (which, ands)}


def saturating(rec, lines):
    cols, seen, r = [], {}, None
    if len(lines) > rec["max_columns"]:
        raise Refuse("more than %d columns" % rec["max_columns"])
    for no, line in lines:
        if set(line) - {"0", "1"}:
            raise Refuse("line %d: a column is a string of 0/1" % no)
        if r is None:
            r = len(line)
            if str(r) not in rec["cells"]:
                raise Refuse("r = %d is not offered (offered: %s)" % (r, ", ".join(sorted(rec["cells"]))))
        elif len(line) != r:
            raise Refuse("line %d: length %d, the first column has %d" % (no, len(line), r))
        v = int(line, 2)
        if v == 0:
            raise Refuse("line %d: the zero vector is not allowed" % no)
        if v in seen:
            raise Refuse("line %d repeats the column of line %d" % (no, seen[v]))
        seen[v] = no
        cols.append(v)
    cov = {0} | set(cols)
    for a, b in itertools.combinations(cols, 2):
        cov.add(a ^ b)
    if len(cov) != 1 << r:
        miss = next(v for v in range(1 << r) if v not in cov)
        raise Refuse("covering radius above 2: %s is not 0, a column or a sum of two columns" % format(miss, "0%db" % r),
                     value=len(cols))
    beat = rec["cells"][str(r)]
    n = len(cols)
    return {"value": n, "improved": n < beat, "details": {"r": r, "beat": beat},
            "reason": "%s: %d columns with covering radius 2 for r = %d, the record is %d"
                      % ("valid" if n < beat else "no improvement", n, r, beat)}


def coveringarray(rec, lines):
    t = rec["strength"]
    if len(lines) > rec["max_rows"]:
        raise Refuse("more than %d rows" % rec["max_rows"])
    rows, k = [], None
    for no, line in lines:
        if set(line) - {"0", "1"}:
            raise Refuse("line %d: a row is a string of 0/1" % no)
        if k is None:
            k = len(line)
            if str(k) not in rec["cells"]:
                raise Refuse("k = %d columns is not offered (offered: %s)" % (k, ", ".join(sorted(rec["cells"], key=int))))
        elif len(line) != k:
            raise Refuse("line %d: %d symbols, the first row has %d" % (no, len(line), k))
        rows.append(line)
    colbits = [sum(1 << i for i, r in enumerate(rows) if r[c] == "1") for c in range(k)]
    allr = (1 << len(rows)) - 1
    for cs in itertools.combinations(range(k), t):
        for pat in range(1 << t):
            m = allr
            for j, c in enumerate(cs):
                m &= colbits[c] if pat >> j & 1 else allr ^ colbits[c]
            if not m:
                raise Refuse("columns %s never show the pattern %s" % ([c + 1 for c in cs],
                                                                      "".join(str(pat >> j & 1) for j in range(t))),
                             value=len(rows))
    N, beat = len(rows), rec["cells"][str(k)]
    return {"value": N, "improved": N < beat, "details": {"k": k, "beat": beat},
            "reason": "valid: CA(%d;%d,%d,2), %s %d" % (N, t, k, "below the record" if N < beat else
                                                        "no improvement: the record is", beat)}


def check(rec, lines):
    return {"boomerang": boomerang, "nonlinearity": nonlinearity, "circuit": circuit, "saturating": saturating,
            "coveringarray": coveringarray}[rec["test"]](rec, lines)


if __name__ == "__main__":
    C.run("boolfn", check)
