"""Plans and matrix chains.

    python3 -I chains.py records/<problem id>.json <answer file>

record "test":
  plan    first line `vars n`; then lines `action P E`, where P and E are literals +i or -i (variable i in 1..n,
          + true, - false): when P holds, the action makes E hold; then `start s` and `goal g`, each n characters
          0/1 (character i is variable i). The shortest plan from start to goal is found exactly by breadth-first
          search over the 2^n states. Value = its length (the goal must be reachable), accepted above the record.
  baker   a chain of steps, each written `step m n`, then m lines of n integers (R), then n lines of m integers (S);
          entries are integers 0 <= x < 10^12. Checked with exact integers: R_1 S_1 = the record's start matrix,
          S_i R_i = R_(i+1) S_(i+1), S_L R_L = the record's end matrix. Value = number of steps; any valid chain is
          accepted (none is known).
"""
import importlib.util
import os
import re
from collections import deque

_spec = importlib.util.spec_from_file_location(
    "_cs_common", os.path.join(os.path.dirname(os.path.realpath(__file__)), "_common.py"))
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)
Refuse, short = C.Refuse, C.short
LIT = re.compile(r"([+-])([1-9][0-9]?)")


def plan(rec, lines):
    no, head = lines[0]
    t = head.split()
    if len(t) != 2 or t[0] != "vars":
        raise Refuse("line %d: the first line must be `vars n`" % no)
    n = C.parse_int(t[1], no, 1, 20)
    if n != rec["vars"]:
        raise Refuse("this problem asks for %d variables, the file has %d" % (rec["vars"], n))
    acts, start, goal = [], None, None

    def lit(tok, no):
        m = LIT.fullmatch(tok)
        if not m or not 1 <= int(m.group(2)) <= n:
            raise Refuse("line %d: %s is not a literal +i or -i with i in 1..%d" % (no, short(tok), n))
        return int(m.group(2)) - 1, m.group(1) == "+"
    for no, line in lines[1:]:
        t = line.split()
        if t[0] == "action" and len(t) == 3:
            acts.append((lit(t[1], no), lit(t[2], no)))
            if len(acts) > rec["max_actions"]:
                raise Refuse("more than %d actions" % rec["max_actions"])
        elif t[0] in ("start", "goal") and len(t) == 2:
            if len(t[1]) != n or set(t[1]) - {"0", "1"}:
                raise Refuse("line %d: a state is %d characters 0/1" % (no, n))
            s = sum(1 << i for i, ch in enumerate(t[1]) if ch == "1")
            if t[0] == "start":
                if start is not None:
                    raise Refuse("line %d: a second start" % no)
                start = s
            else:
                if goal is not None:
                    raise Refuse("line %d: a second goal" % no)
                goal = s
        else:
            raise Refuse("line %d: expected `action P E`, `start s` or `goal g`, found %s" % (no, short(line)))
    if start is None or goal is None:
        raise Refuse("a start and a goal are needed")
    dist = {start: 0}
    dq = deque([start])
    while dq:
        s = dq.popleft()
        if s == goal:
            break
        for (pv, pb), (ev, eb) in acts:
            if (s >> pv & 1) == pb:
                u = s | (1 << ev) if eb else s & ~(1 << ev)
                if u not in dist:
                    dist[u] = dist[s] + 1
                    dq.append(u)
    if goal not in dist:
        raise Refuse("the goal cannot be reached from the start")
    L = dist[goal]
    return {"value": L, "improved": L > rec["record"],
            "reason": "%s: the shortest plan has %d actions, the record is %d"
                      % ("valid" if L > rec["record"] else "no improvement", L, rec["record"])}


def mat_mul(A, B):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in A]


def baker(rec, lines):
    steps, i = [], 0
    while i < len(lines):
        no, line = lines[i]
        t = line.split()
        if len(t) != 3 or t[0] != "step":
            raise Refuse("line %d: expected `step m n`, found %s" % (no, short(line)))
        m, n = C.parse_int(t[1], no, 1, rec["max_size"]), C.parse_int(t[2], no, 1, rec["max_size"])
        rows = []
        for need in [n] * m + [m] * n:
            i += 1
            if i >= len(lines):
                raise Refuse("the file ends inside the step of line %d" % no)
            rno, rl = lines[i]
            toks = rl.split()
            if len(toks) != need:
                raise Refuse("line %d: %d entries, %d expected" % (rno, len(toks), need))
            rows.append([C.parse_int(x, rno, 0, 10 ** 12 - 1, "entry", 12) for x in toks])
        steps.append((no, rows[:m], rows[m:]))
        if len(steps) > rec["max_steps"]:
            raise Refuse("more than %d steps" % rec["max_steps"])
        i += 1
    work = sum(2 * len(R) * len(S) * len(R) + 2 * len(S) * len(R) * len(S) for _, R, S in steps)
    if work > rec["max_work"]:
        raise Refuse("the matrices are too large to multiply within the limits (%d products, limit %d)"
                     % (work, rec["max_work"]))
    cur = rec["start"]
    for k, (no, R, S) in enumerate(steps):
        RS = mat_mul(R, S)
        if RS != cur:
            raise Refuse("step of line %d: R*S is not %s" % (no, "the start matrix" if k == 0 else
                                                              "S*R of the previous step"))
        cur = mat_mul(S, R)
    if cur != rec["end"]:
        raise Refuse("the last step's S*R is not the end matrix %s" % rec["end"])
    return {"value": len(steps), "improved": True, "reason": "valid chain of %d steps" % len(steps)}


def check(rec, lines):
    return {"plan": plan, "baker": baker}[rec["test"]](rec, lines)


if __name__ == "__main__":
    C.run("chains", check)
