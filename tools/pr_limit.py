#!/usr/bin/env python3
"""Limit open PRs per author. Only trusted main supplies code, policy and the receipt index."""
from collections import defaultdict
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import time
from urllib.error import HTTPError
from urllib.request import build_opener, HTTPRedirectHandler, Request

REPO = "lefttosolve2/open-math-agents"
BASE = "/repos/" + REPO
LOGIN = re.compile(r"[A-Za-z0-9][A-Za-z0-9-]{0,38}")
OID = re.compile("[a-f0-9]{40}")
MATH = ("proofs/", "statements/", "reductions/")
MATH_FILE = re.compile(r"(proofs|statements|reductions)/[A-Za-z0-9_.'-]{1,200}\.lean")
QUERY = """query($cursor:String) {
  repository(owner:"lefttosolve2",name:"open-math-agents") {
    pullRequests(states:OPEN,first:100,after:$cursor,orderBy:{field:CREATED_AT,direction:ASC}) {
      totalCount pageInfo { endCursor hasNextPage }
      nodes { number createdAt author { __typename login ... on User { databaseId } } }
    }
  }
}"""


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def instant(s):
    require(re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]{3})?Z", s), "invalid time")
    return datetime.fromisoformat(s[:-1] + "+00:00")


def maintainers(raw):
    names = {x.strip().lower() for x in raw.split(",") if x.strip()}
    require(all(LOGIN.fullmatch(n) for n in names), "bad maintainer list")
    return names


def receipts(path, expected):
    digest, index, seen = hashlib.sha256(), {}, set()
    with path.open("rb") as f:
        for line in f:
            digest.update(line)
            row = json.loads(line)
            pr, head, name, seq = (row[k] for k in ("pr", "head", "path", "seq"))
            require(type(pr) is int and pr > 0 and OID.fullmatch(head) and MATH_FILE.fullmatch(name)
                    and type(seq) is int and seq > 0 and seq not in seen
                    and row["url"] == f"https://lefttosolve.com/r/{seq}", "invalid imported receipt")
            seen.add(seq)
            value = (head, instant(row["filed_at"]))
            pin, paths = index.setdefault(pr, (value, {}))
            require(value == pin and name not in paths, "conflicting imported receipt")
            paths[name] = seq
    require(digest.hexdigest() == expected, "missing or unverified receipt inventory")
    return index


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


def api(path, body=None, method="GET"):
    token = os.environ["GH_TOKEN"]
    if method == "GET" and re.fullmatch(BASE + r"/collaborators/[A-Za-z0-9-]+/permission", path):
        token = os.environ.get("REVIEW_TOKEN") or token
    req = Request("https://api.github.com" + path, method=method,
                  data=json.dumps(body).encode() if body is not None else None,
                  headers={"Authorization": "Bearer " + token,
                           "Accept": "application/vnd.github+json", "Content-Type": "application/json",
                           "User-Agent": "lefttosolve-pr-limit"})
    with build_opener(NoRedirect).open(req, timeout=30) as resp:
        require(resp.status == 200, "unexpected GitHub response")
        return json.load(resp)


def global_authors(call):
    # Discovery only. A busy repository can change on every page. Never
    # choose a keeper or authorize a closure using these cross-account rows.
    # reconcile() independently reads all open filings for each candidate.
    authors, numbers, cursors = defaultdict(list), set(), set()
    cursor, total, shifted = None, None, False
    while True:
        reply = call("/graphql", {"query": QUERY, "variables": {"cursor": cursor}}, "POST")
        require(not reply.get("errors"), "incomplete GraphQL result")
        page = reply["data"]["repository"]["pullRequests"]
        if total is None:
            total = page["totalCount"]
        require(type(page["totalCount"]) is int and page["totalCount"] >= 0, "invalid inventory count")
        shifted |= total != page["totalCount"]
        for pr in page["nodes"]:
            n, author = pr["number"], pr["author"]
            require(type(n) is int and n > 0 and n not in numbers, "duplicate PR in scan")
            numbers.add(n)
            if author and author["__typename"] == "User":
                uid, login = author["databaseId"], author["login"]
                require(type(uid) is int and uid > 0 and LOGIN.fullmatch(login), "ambiguous author")
                authors[(uid,login)].append((instant(pr["createdAt"]),n))
        info = page["pageInfo"]
        if info["hasNextPage"] is False:
            break
        cursor = info["endCursor"]
        require(info["hasNextPage"] is True and cursor and cursor not in cursors and page["nodes"], "incomplete scan")
        cursors.add(cursor)
    if shifted:
        log("Open PR count changed during discovery. Rechecking each candidate independently.")
    else:
        require(len(numbers) == total, "truncated PR inventory")
    return [key for key, rows in authors.items() if len(rows) > 1]


def pages(call, path, limit=None):
    seen = set()
    page = 1
    sep = "&" if "?" in path else "?"
    while True:
        rows = call(f"{path}{sep}per_page=100&page={page}")
        require(type(rows) is list and len(rows) <= 100, "bad REST page")
        for row in rows:
            key = row["filename"] if limit is not None else row["number"]
            require(key not in seen, "overlapping REST pages")
            seen.add(key)
            yield row
        if len(rows) < 100 or (limit is not None and len(seen) == limit):
            break
        page += 1
    require(limit is None or len(seen) == limit, "incomplete file list")


def author_prs(call, uid, login):
    # Issues also returns pull requests. Filter only after paging all issue types.
    result = []
    for row in pages(call, BASE + f"/issues?creator={login}&state=open&sort=created&direction=asc"):
        require(row["user"]["id"] == uid and row["state"] == "open" and
                row["user"]["login"].lower() == login.lower(), "creator changed")
        if "pull_request" in row:
            require(type(row["number"]) is int and row["number"] > 0, "bad PR number")
            result.append((instant(row["created_at"]), row["number"]))
    return sorted(result)


def ordinary(call, uid, login):
    try:
        response = call(BASE + f"/collaborators/{login}/permission")
    except HTTPError as exc:
        raise RuntimeError(f"permission check returned {exc.code}, holding all of this author's PRs") from None
    require(response["user"]["id"] == uid and response["user"]["login"].lower() == login.lower(), "renamed user")
    # 'permission' maps maintain to write. Require the exact modern role too.
    return (response["role_name"], response["permission"]) in {
        ("none","none"), ("read","read"), ("triage","read"), ("write","write")}


def current(call, uid, item):
    created, n = item
    pr = call(BASE + f"/pulls/{n}")
    require(pr["number"] == n and pr["user"]["id"] == uid and instant(pr["created_at"]) == created
            and pr["base"]["repo"]["full_name"] == REPO and OID.fullmatch(pr["head"]["sha"]), "PR changed")
    return pr


def eligible(call, pr, cutoff, index, drain=False):
    # The migration window is inclusive. New PRs never had historical filing priority.
    created = instant(pr["created_at"])
    n = pr["number"]
    # Never reclassify a known import as an ordinary code PR after a force
    # push, a base change or a diff against main that no longer shows math.
    if n in index and (created > cutoff or index[n][0] != (pr["head"]["sha"], created)):
        return False
    if created > cutoff:
        return not drain
    if drain and (pr.get("draft") is not False or pr["number"] not in index):
        return False
    count = pr["changed_files"]
    if type(count) is not int or not 1 <= count <= 3000:
        return False
    paths = set()
    for f in pages(call, BASE + f"/pulls/{n}/files", count):
        if drain and (not f["filename"].startswith(MATH) or "previous_filename" in f or
                      not (f.get("status") == "added" or
                           f.get("status") == "modified" and f["filename"].startswith("proofs/"))):
            return False
        for name in (f["filename"], f.get("previous_filename", "")):
            if name.startswith(MATH):
                paths.add(name)
    if not paths:
        return not drain and n not in index
    pin, imported = index.get(n, (None, {}))
    return (pin == (pr["head"]["sha"],created) and paths == set(imported)
            and pr["base"]["ref"] == "main")


def log(message):
    print(message, flush=True)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"],"a") as f:
            print("- " + message, file=f)


def reconcile(call, uid, login, exempt, cutoff, index, apply, budget, drain=()):
    require(type(uid) is int and uid > 0 and LOGIN.fullmatch(login), "invalid user")
    log(f"GitHub account {uid}, {'apply' if apply else 'audit'}")
    if login.lower() in exempt or not ordinary(call,uid,login):
        log("exempt or uncertain role")
        return 0
    if drain:
        require(0 < len(drain) <= 5 and all(type(n) is int and n in index for n in drain), "unverified selection")
        keeper, targets = None, [(index[n][0][1],n) for n in drain]
    else:
        queue = author_prs(call,uid,login)
        if len(queue) < 2:
            log("no excess open pull requests")
            return 0
        keeper = queue[0]
        # Prioritize the newest excess filings, including the triggering event. A
        # backlog of unimported PRs must never mask new duplicates indefinitely.
        targets = list(reversed(queue[1:]))
        log(f"keep oldest #{keeper[1]}")
    changes = 0
    for target in targets[:20]:
        if changes >= budget:
            break
        n = target[1]
        candidate = current(call,uid,target)
        if candidate["state"] != "open" or not eligible(call,candidate,cutoff,index,bool(drain)):
            log(f"hold #{n} pending migration review")
            continue

        def keeper_open():
            return keeper is None or current(call,uid,keeper)["state"] == "open"

        def same_revision(latest):
            return (latest["head"]["sha"] == candidate["head"]["sha"] and
                    latest["base"]["sha"] == candidate["base"]["sha"] and
                    latest["base"]["ref"] == candidate["base"]["ref"] and
                    latest.get("draft") == candidate.get("draft"))

        latest = current(call,uid,target)
        if not (latest["state"] == "open" and same_revision(latest) and keeper_open() and ordinary(call,uid,login)):
            log(f"hold #{n}, author or revision changed")
            break
        if n in index and (candidate["head"]["sha"],target[0]) == index[n][0]:
            first = min(index[n][1].values())
            log(f"#{n} has {len(index[n][1])} imported files, first receipt https://lefttosolve.com/r/{first}")
        log(f"{'close' if apply else 'would close'} #{n} head {candidate['head']['sha']}")
        if apply:
            path = BASE + f"/pulls/{n}"
            result = call(path, {"state":"closed"}, "PATCH")
            require(result["number"] == n and result["state"] == "closed", "close not confirmed")
            # GitHub has no compare-and-close primitive. Compensate for edits or a
            # keeper closure crossing the write. Never merge or delete branches.
            try:
                ok = same_revision(result) and keeper_open() and ordinary(call,uid,login)
            except Exception:
                ok = False
            if not ok:
                restored = call(path, {"state":"open"}, "PATCH")
                require(restored["state"] == "open", "manual recovery needed")
                raise RuntimeError(f"race detected, reopened #{n}")
            log(f"confirmed closed #{n}")
            time.sleep(2)
        changes += 1
    return changes


def selection(raw):
    require(re.fullmatch(r"[1-9][0-9]{0,9}(,[1-9][0-9]{0,9}){0,4}", raw), "list 1-5 PRs separated by commas")
    numbers = list(map(int,raw.split(",")))
    require(len(set(numbers)) == len(numbers), "duplicate PR number")
    return numbers


def plan(call,event,drain,raw,index,window):
    groups = defaultdict(list)
    if drain:
        for n in selection(raw):
            require(n in index, "selection missing imported receipt")
            pr = call(BASE + f"/pulls/{n}")
            author = pr["user"]
            require(author["type"] == "User" and pr["number"] == n, "invalid drain candidate")
            groups[(author["id"],author["login"])].append(n)
    elif event is not None:
        author = event["pull_request"]["user"]
        if author["type"] == "User":
            groups[(author["id"],author["login"])] = []
    else:
        # Keep the repository-wide Actions token budget bounded. Rotate the first author
        # so a held group cannot starve the next scheduled window.
        authors = sorted(global_authors(call))
        if authors:
            first = (window * 12) % len(authors)
            for key in (authors[first:]+authors[:first])[:12]:
                groups[key] = []
    result = []
    for (uid,login), ids in groups.items():
        require(type(uid) is int and uid > 0 and LOGIN.fullmatch(login), "ambiguous account")
        result.append(dict(uid=uid, login=login, ids=ids))
    return result


def main():
    mode = os.environ.get("LIMIT_MODE","off")
    require(mode in {"audit","apply"} and os.environ["GITHUB_REPOSITORY"] == REPO, "disabled or not upstream")
    trigger = os.environ["GITHUB_EVENT_NAME"]
    action = os.environ.get("LIMIT_ACTION") or "limit"
    drain = action in {"audit-imports","drain-imports"}
    require(action == "limit" or (trigger == "workflow_dispatch" and drain), "manual drain only")
    apply = mode == "apply" and action != "audit-imports"
    if apply:
        require(os.environ.get("MIGRATION_VERIFIED") == "1", "parity, capacity and recovery not confirmed")
    if action == "drain-imports":
        require(apply and os.environ.get("DRAIN_ENABLED") == "1", "manual drain disabled")
    cutoff = instant(os.environ["LIMIT_CUTOFF"])
    require(cutoff <= datetime.now(timezone.utc), "future cutoff")
    exempt = maintainers(os.environ.get("LIMIT_MAINTAINERS",""))
    index = receipts(Path(".github/pr-limit-receipts.ndjson"), os.environ["LIMIT_SHA256"])
    if os.environ["LIMIT_STEP"] == "plan":
        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text()) if trigger == "pull_request_target" else None
        jobs = plan(api,event,drain,os.environ.get("LIMIT_PRS",""),index,int(time.time()//7200))
        with open(os.environ["GITHUB_OUTPUT"],"a") as out:
            print("authors=" + json.dumps(jobs,separators=(",",":")),file=out)
    else:
        job = json.loads(os.environ["LIMIT_JOB"])
        require(bool(job["ids"]) == drain, "mode changed")
        if drain:
            require(set(job["ids"]) <= set(selection(os.environ["LIMIT_PRS"])), "selection changed")
        reconcile(api,job["uid"],job["login"],exempt,cutoff,index,apply,3 if not drain else 5,job["ids"])


if __name__ == "__main__":
    main()
