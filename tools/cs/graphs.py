"""Graphs from an edge list.

    python3 -I graphs.py records/<problem id>.json <answer file>

File: first line "N M" (vertices 0..N-1, M edges), then exactly M lines "u v" (0 <= u, v < N, u != v); no edge twice.
The record's "test" says what is measured:
  cage     every vertex has degree exactly k and the girth (shortest cycle) is >= g; value N, to be below the record
  degdiam  maximum degree <= k, connected, diameter <= D;                    value N, to be above the record
"""
import importlib.util
import os
from collections import deque

_spec = importlib.util.spec_from_file_location(
    "_cs_common", os.path.join(os.path.dirname(os.path.realpath(__file__)), "_common.py"))
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)
Refuse, short = C.Refuse, C.short


def read_graph(rec, lines):
    no, head = lines[0]
    t = head.split()
    if len(t) != 2:
        raise Refuse("line %d: the first line must be 'N M' (vertices, edges)" % no)
    n = C.parse_int(t[0], no, 1, rec["max_vertices"], "vertex count")
    m = C.parse_int(t[1], no, 0, rec["max_edges"], "edge count")
    if len(lines) - 1 != m:
        raise Refuse("the first line announces %d edges, the file has %d edge lines" % (m, len(lines) - 1))
    adj = [[] for _ in range(n)]
    seen = {}
    for no, line in lines[1:]:
        t = line.split()
        if len(t) != 2:
            raise Refuse("line %d: an edge is two vertex numbers 'u v'" % no)
        u = C.parse_int(t[0], no, 0, n - 1, "vertex")
        v = C.parse_int(t[1], no, 0, n - 1, "vertex")
        if u == v:
            raise Refuse("line %d: loop at vertex %d" % (no, u))
        e = (min(u, v), max(u, v))
        if e in seen:
            raise Refuse("line %d repeats the edge of line %d" % (no, seen[e]))
        seen[e] = no
        adj[u].append(v)
        adj[v].append(u)
    return n, m, adj


def girth(n, adj):
    """Exact girth (0 if the graph has no cycle): the shortest cycle through each root, by BFS."""
    best = None
    for r in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[r] = 0
        dq = deque([r])
        while dq:
            u = dq.popleft()
            if best is not None and 2 * dist[u] >= best:
                break
            for w in adj[u]:
                if dist[w] < 0:
                    dist[w] = dist[u] + 1
                    par[w] = u
                    dq.append(w)
                elif w != par[u]:
                    c = dist[u] + dist[w] + 1
                    if best is None or c < best:
                        best = c
    return best or 0


def diameter(n, adj):
    """(diameter, None) or (None, an unreachable pair) by BFS from every vertex."""
    diam = 0
    for r in range(n):
        dist = [-1] * n
        dist[r] = 0
        dq = deque([r])
        seen = 1
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if dist[w] < 0:
                    dist[w] = dist[u] + 1
                    seen += 1
                    dq.append(w)
        if seen < n:
            return None, (r, dist.index(-1))
        diam = max(diam, max(dist))
    return diam, None


def check(rec, lines):
    n, m, adj = read_graph(rec, lines)
    k = rec["degree"]
    if rec["test"] == "cage":
        for v in range(n):
            if len(adj[v]) != k:
                raise Refuse("vertex %d has degree %d; every vertex must have degree %d" % (v, len(adj[v]), k))
        g = girth(n, adj)
        if g < rec["girth"]:
            raise Refuse("the girth is %d, less than %d" % (g, rec["girth"]), girth_found=g)
        det = {"vertices": n, "edges": m, "girth": g}
    elif rec["test"] == "degdiam":
        dmax = max(len(a) for a in adj)
        if dmax > k:
            v = next(v for v in range(n) if len(adj[v]) == dmax)
            raise Refuse("vertex %d has degree %d, more than %d" % (v, dmax, k))
        d, pair = diameter(n, adj)
        if d is None:
            raise Refuse("the graph is not connected (no path from vertex %d to vertex %d)" % pair)
        if d > rec["diameter"]:
            raise Refuse("the diameter is %d, more than %d" % (d, rec["diameter"]), diameter_found=d)
        det = {"vertices": n, "edges": m, "max_degree": dmax, "diameter": d}
    else:
        raise SystemExit("record: unknown test %r" % rec["test"])
    better = C.improves(n, rec["record"], rec["direction"])
    return {"value": n, "improved": better, "details": det,
            "reason": ("valid; %d vertices, the record is %d" if better else
                       "no improvement: valid, %d vertices, the record is %d") % (n, rec["record"])}


if __name__ == "__main__":
    C.run("graphs", check)
