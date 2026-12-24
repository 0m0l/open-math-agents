"""Graphs (graphs.py): known record graphs, wrong ones off by one edge, duplicates, malformed files."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
from harness import expect, record, lines, known, done  # noqa: E402

G = "graphs"
J = "\n".join

KN = (("cage-3-13", "cage_3_13_272.graph", 272), ("cage-3-14", "cage_3_14_372.graph", 372),
      ("cage-3-15", "cage_3_15_620.graph", 620), ("cage-3-16", "cage_3_16_702.graph", 702),
      ("degdiam-3-5", "dd_3_5_70.graph", 70), ("degdiam-3-6", "dd_3_6_132.graph", 132),
      ("degdiam-3-8", "dd_3_8_360.graph", 360), ("degdiam-4-3", "dd_4_3_41.graph", 41),
      ("degdiam-5-3", "dd_5_3_76.graph", 76), ("degdiam-8-2", "dd_8_2_57.graph", 57))
for pid, f, n in KN:
    expect("record-equal %s (%s)" % (pid, f), G, pid, known(f), value=n, reason="no improvement")
expect("smaller known: (3,14) graph on 384 vertices", G, "cage-3-14", known("cage_3_14_384.graph"), value=384,
       reason="no improvement")
for pid, f, n in KN:
    r = record(pid, record=n + 2 if pid.startswith("cage") else n - 1)
    expect("accepted vs moved record %s" % pid, G, r, known(f), verdict="accepted", value=n)


def edges(f):
    l = lines(f)
    return l[0], [tuple(map(int, x.split())) for x in l[1:]]


# off by one edge
head, E = edges("cage_3_13_272.graph")
u, v = E[0]
w = next(x for e in E for x in e if x not in (u, v) and (min(u, x), max(u, x)) not in E)
E2 = [(u, w)] + E[1:]
expect("cage: one edge moved to another endpoint (degrees 4 and 2)", G, "cage-3-13",
       J([head] + ["%d %d" % e for e in E2]), reason="degree")
adj = {}
for a, b in E:
    adj.setdefault(a, []).append(b)
    adj.setdefault(b, []).append(a)
a = 0
b = adj[a][0]
c = next(x for x in adj[b] if x != a)
d = next(x for x in adj[c] if x != b)
x = next(t for t in adj[a] if t != b)
y = next(t for t in adj[d] if t != c and t not in adj[x] and t != x)
key = lambda p, q: (min(p, q), max(p, q))
E3 = [e for e in E if e not in (key(a, x), key(d, y))] + [key(a, d), key(x, y)]
expect("cage: two edges switched, closing a 4-cycle (degrees kept)", G, "cage-3-13",
       J(["272 408"] + ["%d %d" % e for e in E3]), reason="girth is 4")
expect("cage: an edge repeated (reversed)", G, "cage-3-13", J(["272 409"] + ["%d %d" % e for e in E] +
                                                             ["%d %d" % (E[3][1], E[3][0])]), reason="repeats the edge")
head, E = edges("dd_4_3_41.graph")
p = next((i, j) for i in range(41) for j in range(i + 1, 41) if (i, j) not in E)
expect("degdiam 4-3: one edge added (degree 5)", G, "degdiam-4-3", J(["41 83"] + ["%d %d" % e for e in E + [p]]),
       reason="degree 5")
expect("degdiam 4-3: one edge removed (diameter or degree check)", G, "degdiam-4-3",
       J(["41 81"] + ["%d %d" % e for e in E[1:]]), reason="")
expect("degdiam 3-5 given the (3,8) graph: diameter 8", G, "degdiam-3-5", known("dd_3_8_360.graph"),
       reason="diameter is 8")
E2 = E + [(a + 41, b + 41) for a, b in E]
expect("degdiam 4-3: two disjoint copies (not connected)", G, "degdiam-4-3",
       J(["82 %d" % len(E2)] + ["%d %d" % e for e in E2]), reason="not connected")
expect("cage given an isolated vertex", G, "cage-3-13", J(["273 408"] + lines("cage_3_13_272.graph")[1:]),
       reason="degree 0")

# malformed
body = lines("dd_4_3_41.graph")[1:]
for name, txt, why in (
        ("header with 3 numbers", J(["41 82 1"] + body), "first line"),
        ("fewer edges than announced", J(["41 83"] + body), "announces 83"),
        ("vertex out of range", J(["41 82"] + body[:-1] + ["0 41"]), "outside 0..40"),
        ("loop", J(["41 82"] + body[:-1] + ["5 5"]), "loop"),
        ("negative vertex", J(["41 82"] + body[:-1] + ["-1 3"]), "outside"),
        ("leading zero", J(["41 82"] + body[:-1] + ["03 7"]), "not a plain integer"),
        ("plus sign", J(["41 82"] + body[:-1] + ["+3 7"]), "not a plain integer"),
        ("decimal", J(["41 82"] + body[:-1] + ["3.0 7"]), "not a plain integer"),
        ("huge number", J(["41 82"] + body[:-1] + ["9" * 300 + " 7"]), "not a plain integer"),
        ("line too long", J(["41 82"] + body[:-1] + ["9" * 5000 + " 7"]), "longer than 4096"),
        ("three numbers on an edge line", J(["41 82"] + body[:-1] + ["1 2 3"]), "two vertex numbers"),
        ("too many vertices", "2001 0\n", "outside 1..2000"),
        ("unicode digits", J(["41 82"] + body[:-1] + ["\u0663 7"]), "byte 0x"),
):
    expect("malformed: " + name, G, "degdiam-4-3", txt, reason=why)
# the measured girth and diameter, recomputed by other methods (edge-deletion BFS; Floyd-Warshall)
from collections import deque  # noqa: E402
from harness import run, FAILS, COUNT  # noqa: E402


def other_girth(n, E):
    adj = [set() for _ in range(n)]
    for a, b in E:
        adj[a].add(b); adj[b].add(a)
    best = 10 ** 9
    for a, b in E:  # shortest a-b path without the edge ab, plus the edge
        dist = {a: 0}
        dq = deque([a])
        while dq and b not in dist:
            t = dq.popleft()
            for w in adj[t]:
                if (t, w) in ((a, b), (b, a)) or w in dist:
                    continue
                dist[w] = dist[t] + 1
                dq.append(w)
        if b in dist:
            best = min(best, dist[b] + 1)
    return best


def other_diam(n, E):
    INF = 10 ** 9
    d = [[0 if i == j else INF for j in range(n)] for i in range(n)]
    for a, b in E:
        d[a][b] = d[b][a] = 1
    for k in range(n):
        dk = d[k]
        for i in range(n):
            dik = d[i][k]
            if dik == INF:
                continue
            di = d[i]
            for j in range(n):
                if dik + dk[j] < di[j]:
                    di[j] = dik + dk[j]
    return max(max(r) for r in d)


for pid, f, n in KN:
    head, E = edges(f)
    v = run(G, pid, known(f))[0]
    COUNT[0] += 1
    if pid.startswith("cage"):
        got, want = v.get("girth"), other_girth(n, E)
    else:
        got, want = v.get("diameter"), other_diam(n, E)
    ok = got == want
    print("%s %-58s measured %s, recomputed %s" % ("ok  " if ok else "FAIL", "independent recount " + pid, got, want))
    if not ok:
        FAILS.append("recount " + pid)
head, E = edges("dd_4_3_41.graph")
v = run(G, record("degdiam-4-3", diameter=9), J(["41 81"] + ["%d %d" % e for e in E[1:]]))[0]
COUNT[0] += 1
ok = v.get("diameter") == other_diam(41, E[1:])
print("%s %-58s measured %s" % ("ok  " if ok else "FAIL", "independent recount: 41-graph minus an edge", v.get("diameter")))
if not ok:
    FAILS.append("recount minus edge")
done()
