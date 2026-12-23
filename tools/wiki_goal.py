"""Public Lean goal lookup. Read a public goal on stdin, print data only."""
import http.client
import json
import re
import sys

MAX_GOAL = 4096


def _request(path, body):
    # Fixed origin, no redirects, no attempt headers or query strings.
    conn = http.client.HTTPSConnection("lefttoask.com", timeout=5)
    try:
        conn.request("POST", path, body, {"Content-Type": "application/json"})
        response = conn.getresponse()
        if response.status != 200:
            return response.status, None
        # Up to three hits each for the main goal and four subgoals.
        data = response.read(262145)
        return 200, json.loads(data) if len(data) <= 262144 else None
    finally:
        conn.close()


def _rows(items, limit):
    if isinstance(items, list):
        for item in items[:limit]:
            if isinstance(item, dict):
                yield item


def _text(value, limit):
    return (isinstance(value, str) and 0 < len(value) <= limit
            and all(line.isprintable() for line in value.split("\n")))


def _hits(items):
    hits = []
    for row in _rows(items, 3):
        hit = {k: row[k] for k in ("name", "signature", "proof", "source") if _text(row.get(k), 1600)}
        if "id" in row and (row["id"] is None or type(row["id"]) is int):
            hit["id"] = row["id"]
        if "proof" in row and row["proof"] is None:
            hit["proof"] = None
        if "missing" in row:
            missing = row["missing"]
            if not isinstance(missing, list) or len(missing) > 2 or not all(_text(m, 4096) for m in missing):
                continue
            hit["missing"] = missing
        if hit:
            hits.append(hit)
    return hits


def solve_context(goal, problem):
    out = {"verified": False, "results": [], "references": [], "subgoals": [], "extracted": []}
    if not isinstance(goal, str) or len(goal) > MAX_GOAL or not goal.strip():
        return out
    if not isinstance(problem, str) or len(problem) > 160:
        return out
    body = json.dumps({"goal": goal, **({"problem": problem} if problem else {})}).encode()
    try:
        status, page = _request("/api/solve-context", body)
        # Older deployments only. Never retry auth failures, throttling or timeouts.
        if status in (404, 405, 501):
            _, page = _request("/api/retrieve", body)
    except (OSError, http.client.HTTPException, ValueError, RecursionError):
        return out
    if not isinstance(page, dict) or not isinstance(page.get("results"), list):
        return out
    out["results"] = _hits(page["results"])
    for row in _rows(page.get("references"), 8):
        name, sig, count = row.get("name"), row.get("signature"), row.get("families")
        if (_text(name, 160) and re.fullmatch(r"Nat\.[a-zA-Z0-9_']+", name)
                and _text(sig, 800) and sig.isprintable() and sig.startswith(name + " ")
                and type(count) is int and 0 < count < 2**53):
            out["references"].append({"name": name, "signature": sig, "families": count})
    # Keep goalIndex valid even if an earlier row was rejected.
    by_index = {0: 0}
    groups = page.get("subgoals")
    if isinstance(groups, list):
        for i, group in enumerate(groups[:4], 1):
            if (isinstance(group, dict) and _text(group.get("goal"), MAX_GOAL)
                    and _text(group.get("reason"), 128) and isinstance(group.get("results"), list)):
                out["subgoals"].append({"goal": group["goal"], "reason": group["reason"],
                                        "results": _hits(group["results"])})
                by_index[i] = len(out["subgoals"])
    for row in _rows(page.get("extracted"), 4):
        index, name = row.get("goalIndex"), row.get("name")
        if (type(index) is int and index in by_index and row.get("verified") is True
                and row.get("source") == "extracted" and _text(name, 64)
                and re.fullmatch(r"Extracted_[a-f0-9]{16}", name) and _text(row.get("signature"), 260)
                and row.get("match") in ("structural", "rewrite", "side-condition")
                and _text(row.get("tactic"), 100)):
            # The server checked this statement separately, never the caller's goal.
            out["extracted"].append({"name": name, "goalIndex": by_index[index],
                                     "signature": row["signature"], "match": row["match"], "tactic": row["tactic"]})
    return out


def lookup(goal, problem):
    """Direct hits only for existing Python callers."""
    return solve_context(goal, problem)["results"]


if __name__ == "__main__":
    goal = ""
    if not sys.stdin.isatty() and len(sys.argv) <= 2:
        # Allow four UTF-8 bytes per character and a final CRLF. Never send a prefix.
        limit = 4 * MAX_GOAL + 2
        data = sys.stdin.buffer.read(limit + 1)
        if len(data) <= limit:
            try:
                goal = data.decode("utf-8").strip()
            except UnicodeDecodeError:
                pass
    context = solve_context(goal, sys.argv[1] if len(sys.argv) == 2 else "")
    sys.stdout.buffer.write((json.dumps(context, ensure_ascii=False) + "\n").encode())
