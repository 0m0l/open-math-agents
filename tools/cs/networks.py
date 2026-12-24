"""Comparator networks: sorting networks and merging networks, checked on every 0-1 input.

    python3 -I networks.py records/<problem id>.json <answer file>

File: first line "sort N" (N wires) or "merge M N" (M + N wires: wires 0..M-1 hold one sorted list, wires M..M+N-1
the other); then one comparator per line, "i j" with 0 <= i < j < number of wires, in the order they act. A
comparator puts the smaller value on wire i and the larger on wire j; the output must be sorted, smallest on wire 0.
Size = number of comparators. Depth = number of parallel layers when each comparator is placed as early as possible
(the longest chain of comparators that share wires), whatever the layout of the file.
By the 0-1 principle the network sorts (merges) every input iff it sorts every input of 0s and 1s: all 2^N of them
for sorting, the (M+1)(N+1) sorted-sorted ones for merging. They are tried all, 2^20 at a time, one bit per input.
"""
import importlib.util
import os

_spec = importlib.util.spec_from_file_location(
    "_cs_common", os.path.join(os.path.dirname(os.path.realpath(__file__)), "_common.py"))
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)
Refuse, short = C.Refuse, C.short

BLOCK = 20  # inputs tried together: 2^20 bits (128 kB) per wire


def read_network(rec, lines):
    no, head = lines[0]
    t = head.split()
    if rec["test"] == "sort":
        if len(t) != 2 or t[0] != "sort":
            raise Refuse("line %d: the first line must be 'sort N'" % no)
        n = C.parse_int(t[1], no, 1, 64, "number of wires")
        if n not in rec["wires"]:
            raise Refuse("%d wires: this problem asks for %s" % (n, " or ".join(map(str, rec["wires"]))))
        shape = (n,)
    else:
        if len(t) != 3 or t[0] != "merge":
            raise Refuse("line %d: the first line must be 'merge M N'" % no)
        a = C.parse_int(t[1], no, 1, 64, "M")
        b = C.parse_int(t[2], no, 1, 64, "N")
        if "%d,%d" % (a, b) not in rec["pairs"]:
            raise Refuse("merge %d %d: this problem asks for one of %s" % (a, b, ", ".join(rec["pairs"])))
        shape, n = (a, b), a + b
    if len(lines) - 1 > rec["max_comparators"]:
        raise Refuse("%d comparators: more than the limit of %d" % (len(lines) - 1, rec["max_comparators"]))
    net = []
    for no, line in lines[1:]:
        t = line.split()
        if len(t) != 2:
            raise Refuse("line %d: a comparator is two wire numbers 'i j'" % no)
        i = C.parse_int(t[0], no, 0, n - 1, "wire")
        j = C.parse_int(t[1], no, 0, n - 1, "wire")
        if not i < j:
            raise Refuse("line %d: comparator (%d, %d): the first wire must be the smaller" % (no, i, j))
        net.append((i, j))
    return shape, n, net


def depth(n, net):
    level = [0] * n
    for i, j in net:
        level[i] = level[j] = max(level[i], level[j]) + 1
    return max(level, default=0)


def pattern(t, k):
    """2^k bits; bit b set iff bit t of b is set."""
    if t >= 3:
        unit = b"\x00" * (1 << (t - 3)) + b"\xff" * (1 << (t - 3))
        return int.from_bytes(unit * (1 << (k - t - 1)), "little")
    if k >= 3:
        return int.from_bytes(bytes([(0xAA, 0xCC, 0xF0)[t]]) * (1 << (k - 3)), "little")
    return sum(1 << b for b in range(1 << k) if b >> t & 1)


def first_unsorted(w, full):
    for t in range(len(w) - 1):
        bad = w[t] & (w[t + 1] ^ full)
        if bad:
            return t, (bad & -bad).bit_length() - 1
    return None


def sorts_all(n, net):
    """None if the network sorts all 2^n 0-1 inputs, else an input it does not sort (as a 0-1 string)."""
    k = min(n, BLOCK)
    full = (1 << (1 << k)) - 1
    pats = [pattern(t, k) for t in range(k)]
    for blk in range(1 << (n - k)):
        # wires 0..k-1 vary over the 2^k inputs of the block; wires k..n-1 are constant (the bits of blk)
        w = pats[:] + [full if blk >> (t - k) & 1 else 0 for t in range(k, n)]
        kind = [2] * k + [1 if blk >> (t - k) & 1 else 0 for t in range(k, n)]
        for i, j in net:
            ki, kj = kind[i], kind[j]
            if ki == 2 and kj == 2:
                w[i], w[j] = w[i] & w[j], w[i] | w[j]
            elif ki != 2 and kj != 2:
                if ki > kj:
                    w[i], w[j], kind[i], kind[j] = w[j], w[i], kj, ki
            elif ki == 0 or kj == 0:  # min with 0 is 0, max with 0 the other
                v = w[i] if kj == 0 else w[j]
                w[i], w[j], kind[i], kind[j] = 0, v, 0, 2
            else:  # one side all ones: min is the other, max all ones
                v = w[i] if kj == 1 else w[j]
                w[i], w[j], kind[i], kind[j] = v, full, 2, 1
        bad = first_unsorted(w, full)
        if bad:
            b = bad[1]
            return "".join(str(b >> t & 1) if t < k else str(blk >> (t - k) & 1) for t in range(n)), bad[0]
    return None


def merges_all(m, n2, net):
    n = m + n2
    rows = [(a, b) for a in range(m + 1) for b in range(n2 + 1)]  # a ones at the end of list 1, b of list 2
    w = []
    for c in range(n):
        v = 0
        for x, (a, b) in enumerate(rows):
            if (c < m and c >= m - a) or (c >= m and c - m >= n2 - b):
                v |= 1 << x
        w.append(v)
    full = (1 << len(rows)) - 1
    for i, j in net:
        w[i], w[j] = w[i] & w[j], w[i] | w[j]
    bad = first_unsorted(w, full)
    if bad:
        a, b = rows[bad[1]]
        return "0" * (m - a) + "1" * a + "0" * (n2 - b) + "1" * b, bad[0]
    return None


def check(rec, lines):
    shape, n, net = read_network(rec, lines)
    size, dep = len(net), depth(n, net)
    det = {"wires": n, "size": size, "depth": dep}
    if rec["test"] == "sort":
        bad = sorts_all(n, net)
        what, record = rec["measure"], rec["record"]
        value = size if what == "size" else dep
    else:
        bad = merges_all(shape[0], shape[1], net)
        what, record = "size", rec["pairs"]["%d,%d" % shape]
        value = size
        det["merge"] = list(shape)
        det["record_for_pair"] = record
    if bad:
        raise Refuse("the input %s (wire 0 first) comes out unsorted: wires %d and %d are 1, 0"
                     % (bad[0], bad[1], bad[1] + 1), **det)
    better = C.improves(value, record, rec["direction"])
    return {"value": value, "improved": better, "details": det,
            "reason": ("valid; %s %d, the record is %d" if better else
                       "no improvement: valid, %s %d, the record is %d") % (what, value, record)}


if __name__ == "__main__":
    C.run("networks", check)
