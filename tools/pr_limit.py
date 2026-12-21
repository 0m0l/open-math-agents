#!/usr/bin/env python3
"""Read-only audit of open PRs per author. Only trusted main supplies code, policy and the receipt index."""
from collections import defaultdict
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
from urllib.error import HTTPError
from urllib.request import build_opener, HTTPRedirectHandler, Request

REPO = "lefttosolve2/open-math-agents"
BASE = "/repos/" + REPO
LOGIN = re.compile(r"[A-Za-z0-9][A-Za-z0-9-]{0,38}")
OID = re.compile("[a-f0-9]{40}")
SWEEP_AUTHORS = 6
EXTRAS = 3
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
            pin, paths = index.setdefault(pr, (head, {}))
            require(head == pin and name not in paths, "conflicting imported receipt")
            # The ledger records a separate filing time for each path.
            paths[name] = (instant(row["filed_at"]), seq)
    require(digest.hexdigest() == expected, "missing or unverified receipt inventory")
    return index


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


def api(path, *, cursor=None):
    # The only POST is this fixed read query. REST accepts no body or method input.
    data = None
    if path == "/graphql":
        require(cursor is None or isinstance(cursor, str), "bad cursor")
        data = json.dumps({"query": QUERY, "variables": {"cursor": cursor}}).encode()
    else:
        require(cursor is None and re.fullmatch(BASE + r"/(?:collaborators/[A-Za-z0-9-]+/permission|"
                r"issues\?creator=[A-Za-z0-9-]+&state=open&sort=created&direction=asc&per_page=100&page=[1-9][0-9]*|"
                r"pulls/[1-9][0-9]*(?:/files\?per_page=100&page=[1-9][0-9]*)?)", path), "unexpected route")
    req = Request("https://api.github.com" + path, data=data,
                  headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                           "Accept": "application/vnd.github+json", "Content-Type": "application/json",
                           "User-Agent": "lefttosolve-pr-limit"})
    with build_opener(NoRedirect).open(req, timeout=30) as resp:
        require(resp.status == 200, "unexpected GitHub response")
        return json.load(resp)


def global_authors(call):
    # Discovery only. Before reporting an excess, verify both the
    # target and an older open PR by the same numeric author via REST.
    authors, numbers, cursors = defaultdict(list), set(), set()
    cursor, total, shifted = None, None, False
    while True:
        reply = call("/graphql", cursor=cursor)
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
    inventory = {key: sorted(rows) for key, rows in authors.items() if len(rows) > 1}
    excess = sum(len(rows) - 1 for rows in inventory.values())
    log(f"Discovery only, {len(numbers)} open PRs seen, {len(inventory)} multi-PR user accounts, "
        f"{excess} later filings before exemptions and review")
    return inventory


def actor_window(call, login, window):
    # The issues API includes PRs. Read only through this account's requested
    # window, with a fixed page budget. Do not silently truncate the result.
    require(LOGIN.fullmatch(login), "invalid account")
    uid, found, seen = None, [], set()
    start = 1 + window * EXTRAS
    for page in range(1, 101):
        rows = call(BASE + f"/issues?creator={login}&state=open&sort=created&direction=asc&per_page=100&page={page}")
        require(type(rows) is list and len(rows) <= 100, "bad account page")
        for row in rows:
            user = row["user"]
            if uid is None:
                uid = user["id"]
            require(type(uid) is int and uid > 0 and user["type"] == "User" and user["id"] == uid
                    and user["login"].lower() == login.lower() and row["state"] == "open", "account changed")
            number = row["number"]
            require(number not in seen, "overlapping account pages")
            seen.add(number)
            if "pull_request" in row:
                found.append(filing((row["created_at"],number)))
        if len(rows) < 100 or len(found) >= start + EXTRAS:
            break
    else:
        raise ValueError("account page budget exhausted, window unreviewed")
    found.sort()
    selected = found[start:start + EXTRAS]
    log(f"Account sample for {login}, {len(found)} PRs seen, {len(selected)} later filings selected")
    return [nominees(uid,login,[found[0],*selected])] if selected else []


def files(call, number, count):
    seen = set()
    for page in range(1, (count + 99) // 100 + 1):
        rows = call(BASE + f"/pulls/{number}/files?per_page=100&page={page}")
        require(type(rows) is list and len(rows) == min(count - len(seen), 100), "incomplete file list")
        for row in rows:
            require(row["filename"] not in seen, "overlapping REST pages")
            seen.add(row["filename"])
            yield row


def filing(pair):
    at, number = pair
    require(type(number) is int and number > 0, "bad PR number")
    return instant(at), number


def role(call, uid, login):
    try:
        response = call(BASE + f"/collaborators/{login}/permission")
    except HTTPError as exc:
        raise RuntimeError(f"permission check returned {exc.code}, holding all of this author's PRs") from None
    user = response["user"]
    require(type(user["id"]) is int and user["id"] == uid and user["login"].lower() == login.lower(),
            "renamed user")
    # 'permission' maps maintain to write. Require the exact modern role too.
    pair = response["role_name"], response["permission"]
    if pair in {("admin","admin"), ("maintain","write")}:
        return "exempt"
    if pair in {("none","none"), ("read","read"), ("triage","read"), ("write","write")}:
        return "ordinary"
    return "uncertain"


def current(call, uid, item):
    created, n = item
    pr = call(BASE + f"/pulls/{n}")
    require(pr["number"] == n and pr["user"]["type"] == "User" and pr["user"]["id"] == uid
            and instant(pr["created_at"]) == created and pr["base"]["repo"]["full_name"] == REPO
            and OID.fullmatch(pr["head"]["sha"]) and OID.fullmatch(pr["base"]["sha"]), "PR changed")
    return pr


def eligible(call, pr, cutoff, index, imported_only=False):
    # An old agent can fall back to a PR after losing the site response,
    # even after cutover. Inspect the complete diff before treating it as code.
    created = instant(pr["created_at"])
    n = pr["number"]
    # Never reclassify a known import as an ordinary code PR after a force
    # push, a base change or a diff against main that no longer shows math.
    if n in index and (index[n][0] != pr["head"]["sha"] or
                       not all(created <= filed <= cutoff for filed, _ in index[n][1].values())):
        return False
    if imported_only and n not in index:
        return False
    if n in index and pr.get("draft") is not False:
        return False
    count = pr["changed_files"]
    if type(count) is not int or not 1 <= count <= 3000:
        return False
    paths = set()
    for f in files(call, n, count):
        if f.get("status") == "renamed" and not f.get("previous_filename"):
            return False
        if n in index:
            modified_proof = f.get("status") == "modified" and f["filename"].startswith("proofs/")
            if (not f["filename"].startswith(MATH) or "previous_filename" in f
                    or not (f.get("status") == "added" or modified_proof)):
                return False
        for name in (f["filename"], f.get("previous_filename", "")):
            if name.startswith(MATH):
                paths.add(name)
    if not paths:
        return not imported_only and n not in index
    pin, imported = index.get(n, (None, {}))
    return (pin == pr["head"]["sha"] and paths == set(imported)
            and pr["base"]["ref"] == "main")


def log(message):
    print(message, flush=True)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"],"a") as f:
            print("- " + message, file=f)


def reconcile(call, uid, login, exempt, cutoff, index, candidates, imported_only=False):
    require(type(uid) is int and uid > 0 and LOGIN.fullmatch(login), "invalid user")
    log(f"GitHub account {uid}, audit")
    if login.lower() in exempt:
        log("exempt by explicit maintainer list")
        return 0
    status = role(call,uid,login)
    if status != "ordinary":
        log("verified exempt role" if status == "exempt" else "uncertain role, account unreviewed")
        return 0
    queue = sorted(map(filing, candidates))
    require(len({n for _, n in queue}) == len(queue), "duplicate nominees")
    if imported_only:
        require(0 < len(queue) <= 5 and all(n in index for _,n in queue), "unverified selection")
        keeper, targets = None, queue
    else:
        require(2 <= len(queue) <= EXTRAS + 1, "bad nominees")
        keeper, *targets = queue
        log(f"earliest filing in scan #{keeper[1]}")
    reported = 0
    for i, target in enumerate(targets):
        n = target[1]
        candidate = current(call,uid,target)
        if candidate["state"] != "open" or not eligible(call,candidate,cutoff,index,imported_only):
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
        if latest["state"] != "open" or not same_revision(latest):
            log(f"hold #{n}, revision changed")
            if i + 1 < len(targets):
                log("unreviewed " + ", ".join(f"#{num}" for _,num in targets[i+1:]))
            break
        status = role(call,uid,login)
        if status != "ordinary" or not keeper_open():
            reason = {"ordinary":"earlier PR changed", "exempt":"verified exempt role",
                      "uncertain":"uncertain role"}[status]
            log(reason + ", unreviewed " + ", ".join(f"#{num}" for _,num in targets[i:]))
            break
        if n in index:
            first = min(seq for _,seq in index[n][1].values())
            log(f"#{n} has {len(index[n][1])} imported files, first receipt https://lefttosolve.com/r/{first}")
        label = "receipt metadata matches" if imported_only else "excess open PR"
        log(f"{label} #{n} head {candidate['head']['sha']}")
        reported += 1
    return reported


def selection(raw):
    require(re.fullmatch(r"[1-9][0-9]{0,9}(,[1-9][0-9]{0,9}){0,4}", raw), "list 1-5 PRs separated by commas")
    numbers = list(map(int,raw.split(",")))
    require(len(set(numbers)) == len(numbers), "duplicate PR number")
    return numbers


def nominees(uid, login, rows):
    return dict(uid=uid, login=login, candidates=[
        [t.isoformat(timespec="milliseconds").replace("+00:00","Z"), n] for t,n in rows])


def plan(call, imported_only, raw, index, window, actor=""):
    if imported_only:
        require(not actor, "account filter is for ordinary audits only")
        groups = defaultdict(list)
        for n in selection(raw):
            require(n in index, "selection missing imported receipt")
            pr = call(BASE + f"/pulls/{n}")
            author = pr["user"]
            uid, login = author["id"], author["login"]
            require(author["type"] == "User" and pr["number"] == n and type(uid) is int
                    and uid > 0 and LOGIN.fullmatch(login), "invalid import candidate")
            instant(pr["created_at"])
            groups[uid,login].append([pr["created_at"],n])
        return [dict(uid=uid,login=login,candidates=items) for (uid,login),items in groups.items()]
    require(not raw, "select audit-imports to supply PR numbers")
    if actor:
        return actor_window(call,actor,window)
    inventory = global_authors(call)
    authors = sorted(inventory)
    width = min(SWEEP_AUTHORS, len(authors))
    log(f"Sample only, window {window}, {width} accounts selected, up to {EXTRAS} later filings each")
    # Advance through both dimensions as the operator increases the window.
    jobs = []
    for slot in range(window * width, (window + 1) * width):
        visit, position = divmod(slot, len(authors))
        uid, login = authors[position]
        oldest, *extra = inventory[uid,login]
        start = (visit * EXTRAS) % len(extra)
        selected = [oldest, *(extra[start:] + extra[:start])[:EXTRAS]]
        jobs.append(nominees(uid,login,selected))
    return jobs


def main():
    env = os.environ
    require(env.get("LIMIT_MODE") == "audit" and env.get("GITHUB_REPOSITORY") == REPO
            and env.get("GITHUB_REF") == "refs/heads/main" and env.get("GITHUB_EVENT_NAME") == "workflow_dispatch",
            "disabled or not a manual upstream main audit")
    action = env.get("LIMIT_ACTION")
    require(action in {"audit","audit-imports"} and env.get("LIMIT_STEP") in {"plan","reconcile"}, "invalid audit")
    imported_only = action == "audit-imports"
    raw, window = env.get("LIMIT_PRS",""), env.get("LIMIT_WINDOW","0")
    require(re.fullmatch(r"[0-9]{1,9}",window), "invalid window")
    exempt = maintainers(env.get("LIMIT_MAINTAINERS",""))
    cutoff, index = None, {}
    if imported_only or env.get("LIMIT_CUTOFF") or env.get("LIMIT_SHA256"):
        require(env.get("LIMIT_CUTOFF") and env.get("LIMIT_SHA256"), "receipt pin and cutoff required")
        cutoff = instant(env["LIMIT_CUTOFF"])
        require(cutoff <= datetime.now(timezone.utc), "future cutoff")
        index = receipts(Path(".github/pr-limit-receipts.ndjson"), env["LIMIT_SHA256"])
    actor = env.get("LIMIT_ACTOR","")
    if env["LIMIT_STEP"] == "plan":
        jobs = plan(api,imported_only,raw,index,int(window),actor)
        with open(env["GITHUB_OUTPUT"],"a") as out:
            print("authors=" + json.dumps(jobs,separators=(",",":")),file=out)
    else:
        job = json.loads(env["LIMIT_JOB"])
        require(not actor or (not imported_only and actor == job["login"]), "account selection changed")
        if imported_only:
            require({n for _,n in job["candidates"]} <= set(selection(raw)), "selection changed")
        reconcile(api,job["uid"],job["login"],exempt,cutoff,index,job["candidates"],imported_only)


if __name__ == "__main__":
    main()
