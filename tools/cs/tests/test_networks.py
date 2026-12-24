"""Comparator networks (networks.py). Part "fast": up to 18 wires and the merging networks; part "big": 24, 29
and 32 wires, and the time limit.   python3 -I tests/test_networks.py fast|big"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
from harness import expect, record, lines, known, done, run, FAILS, COUNT  # noqa: E402

N = "networks"
J = "\n".join
part = sys.argv[1] if len(sys.argv) > 1 else "fast"


def comps(f):
    l = lines(f)
    return l[0], l[1:]


def brute_sorts(n, net):
    """independent check, one input at a time (n <= 18)"""
    for x in range(1 << n):
        v = [(x >> t) & 1 for t in range(n)]
        for i, j in net:
            if v[i] > v[j]:
                v[i], v[j] = v[j], v[i]
        if any(v[t] > v[t + 1] for t in range(n - 1)):
            return False
    return True


if part == "fast":
    for pid, f, val in (("sortnet-size-17", "sort_N17L71D12.net", 71), ("sortnet-size-18", "sort_N18L77D12.net", 77),
                        ("sortnet-depth-18", "sort_N18L78D11.net", 11)):
        expect("record-equal %s (%s)" % (pid, f), N, pid, known(f), value=val, reason="no improvement")
        expect("accepted vs record + 1: %s" % pid, N, record(pid, record=val + 1), known(f), verdict="accepted",
               value=val)
    pairs = record("merging-network-open-sizes")["pairs"]
    for pr, c in pairs.items():
        m, n = pr.split(",")
        f = "merge_%s_%s.net" % (m, n)
        expect("record-equal merge %s (Batcher, %d)" % (pr, c), N, "merging-network-open-sizes", known(f), value=c,
               reason="no improvement")
    r = record("merging-network-open-sizes")
    r["pairs"] = dict(r["pairs"], **{"8,15": 45})
    expect("accepted vs raised record merge 8,15", N, r, known("merge_8_15.net"), verdict="accepted", value=44)

    head, C = comps("sort_N17L71D12.net")
    expect("size-17: one comparator removed", N, "sortnet-size-17", J([head] + C[:30] + C[31:]), reason="unsorted")
    i, j = map(int, C[40].split())
    C2 = C[:40] + ["%d %d" % (i, j + 1 if j < 16 else j - 1 if j - 1 > i else j)] + C[41:]
    expect("size-17: one comparator moved by one wire", N, "sortnet-size-17", J([head] + C2), reason="unsorted")
    expect("size-17: a comparator repeated (valid, size 72)", N, "sortnet-size-17", J([head] + C + [C[-1]]), value=72,
           reason="no improvement")
    expect("size-17: reversed comparator", N, "sortnet-size-17", J([head] + ["%d %d" % (j, i)] + C[1:]),
           reason="must be the smaller")
    expect("size-17: comparator i == j", N, "sortnet-size-17", J([head] + ["3 3"] + C[1:]), reason="must be the smaller")
    expect("size-17: wire 17 out of range", N, "sortnet-size-17", J([head] + ["3 17"] + C[1:]), reason="outside 0..16")
    expect("size-17: header 'sort 16'", N, "sortnet-size-17", J(["sort 16"] + C), reason="16 wires")
    expect("size-17: merge header", N, "sortnet-size-17", J(["merge 8 9"] + C), reason="'sort N'")
    expect("size-17: no header", N, "sortnet-size-17", J(C), reason="'sort N'")
    expect("size-17: comparators as (i,j) tuples", N, "sortnet-size-17", J([head, "(0,11)"] + C[1:]),
           reason="two wire numbers")
    expect("size-17: 401 comparators (cap)", N, "sortnet-size-17", J([head] + ["0 1"] * 401), reason="limit of 400")
    head, C = comps("merge_8_15.net")
    expect("merge 8,15: one comparator removed", N, "merging-network-open-sizes", J([head] + C[1:]), reason="unsorted")
    expect("merge 9,16: pair not listed", N, "merging-network-open-sizes", J(["merge 9 16"] + C), reason="one of")
    expect("merge: sort header", N, "merging-network-open-sizes", J(["sort 23"] + C), reason="'merge M N'")
    # independent check of the 0-1 test: random small networks against a one-input-at-a-time simulation
    rnd = random.Random(7)
    agree = 0
    for t in range(60):
        n = rnd.choice([4, 5, 6, 7, 8])
        net = [tuple(sorted(rnd.sample(range(n), 2))) for _ in range(rnd.randint(n, 3 * n))]
        if t % 3 == 0:  # make some of them sorting networks: append an odd-even transposition sort
            net += [(i, i + 1) for r in range(n) for i in range(r % 2, n - 1, 2)]
        r = record("sortnet-size-17", wires=[n], record=10 ** 6)
        v = run(N, r, J(["sort %d" % n] + ["%d %d" % c for c in net]))[0]
        agree += (v["verdict"] == "accepted") == brute_sorts(n, net)
    COUNT[0] += 1
    print("%s %-58s %d/60 agree" % ("ok  " if agree == 60 else "FAIL", "random networks vs. input-by-input check", agree))
    if agree != 60:
        FAILS.append("random networks")
    # the block split (wires >= BLOCK constant within a block), with BLOCK forced down to 3, against the same simulation
    import importlib.util
    spec = importlib.util.spec_from_file_location("nw", os.path.join(os.path.dirname(os.path.dirname(
        os.path.realpath(__file__))), "networks.py"))
    nw = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(nw)
    nw.BLOCK = 3
    agree = 0
    for t in range(200):
        n = rnd.choice([5, 6, 7, 8, 9])
        net = [tuple(sorted(rnd.sample(range(n), 2))) for _ in range(rnd.randint(n, 2 * n))]
        if t % 2 == 0:
            net += [(i, i + 1) for r in range(n) for i in range(r % 2, n - 1, 2)]
            if t % 4 == 0:  # break it in one place
                del net[rnd.randrange(len(net))]
        bad = nw.sorts_all(n, net)
        ok = (bad is None) == brute_sorts(n, net)
        if bad is not None:  # the reported input really comes out unsorted
            v = [int(ch) for ch in bad[0]]
            for i, j in net:
                if v[i] > v[j]:
                    v[i], v[j] = v[j], v[i]
            ok = ok and v[bad[1]] == 1 and v[bad[1] + 1] == 0
        agree += ok
    COUNT[0] += 1
    print("%s %-58s %d/200 agree" % ("ok  " if agree == 200 else "FAIL", "blocks of 2^3 inputs vs. input-by-input", agree))
    if agree != 200:
        FAILS.append("blocks")
else:
    expect("record-equal sortnet-size-24 (N24L120D13)", N, "sortnet-size-24", known("sort_N24L120D13.net"), value=120,
           reason="no improvement")
    head, C = comps("sort_N24L120D13.net")
    expect("size-24: last comparator removed", N, "sortnet-size-24", J([head] + C[:-1]), reason="unsorted")
    expect("record-equal sortnet-depth-29 (N29L165D14)", N, "sortnet-depth-29", known("sort_N29L165D14.net"), value=14,
           reason="no improvement")
    expect("accepted vs record 15: depth-29 at depth 14", N, record("sortnet-depth-29", record=15),
           known("sort_N29L165D14.net"), verdict="accepted", value=14)
    head, C = comps("sort_N29L165D14.net")
    expect("depth-29: one comparator removed in the middle", N, "sortnet-depth-29", J([head] + C[:80] + C[81:]),
           reason="unsorted")
    expect("depth-29: 28 wires refused", N, "sortnet-depth-29", J(["sort 28"] + C[:3]), reason="29 or 30 or 31 or 32")
    expect("record-equal sortnet-size-32 (N32L185D14)", N, "sortnet-size-32", known("sort_N32L185D14.net"), value=185,
           reason="no improvement")
    head, C = comps("sort_N32L185D14.net")
    expect("size-32: first comparator removed", N, "sortnet-size-32", J([head] + C[1:]), reason="unsorted")
    expect("size-32 with 1 s of CPU: time limit", N, record("sortnet-size-32", limits={"cpu_seconds": 1}),
           known("sort_N32L185D14.net"), reason="time limit")
done()
