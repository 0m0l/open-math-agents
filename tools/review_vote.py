#!/usr/bin/env python3
"""Community vote on review reports (issues opened with the "Review report" form). Trusted stage: run from main by the
merger (tools/merger_loop.sh, every 30 minutes) and by .github/workflows/proposals.yml on demand.

It records findings that LOWER a claim (a formal statement that does not say what the problem says, a proof that only
exploits a loophole, a problem already settled elsewhere) and community CHECKS of an accepted result (the statement is
faithful and the result is new). A check never marks anything solved or confirmed: it is listed as "checked by the
community, awaiting maintainer sign-off" (lib/outcome.ts keeps the result pending), so a maintainer only has to sign off.
Nobody who authored the proof file counts for a check. It writes only two small files:
  content/community_review.json                     {"flagged": {...}, "known": {...}, "checked": {...}}
  data/settled_elsewhere/community_reports.json     problems without a proof here that were settled elsewhere

An issue titled "Review: ..." made with the form is applied when
  - its problem id is in the catalogue and not already reviewed by a maintainer (content/open_review.json);
  - at least CONFIRMS other people posted a comment line "/confirm", each qualified to vote (tools/proposal_vote.py
    qualifies(): an account at least MIN_ACCOUNT_DAYS old with pull requests merged here on MIN_MERGED_DAYS different
    days, the first MIN_FIRST_MERGE_DAYS ago, or a maintainer, or listed in .github/trusted-reviewers), none of them
    the reporter;
  - no person qualified to object has "/object" as their latest command (an objection blocks until that person posts
    /confirm). Objecting needs only the lighter rule, qualifies(login, strict=False): one merged pull request here is
    enough, so the stricter rule for confirmations never lets a contested report through;
  - it has been open at least MIN_OPEN_HOURS, and has no "review-hold" label (maintainer veto).
Reporter and confirmers are credited in the entry. The bot comments a tally on each issue and closes applied ones.

Env: GH_TOKEN, REPO. Optional: DRY_RUN=1, CONFIRMS (2), MIN_ACCOUNT_DAYS (60), MIN_MERGED_DAYS (2),
MIN_FIRST_MERGE_DAYS (3) (both read by tools/proposal_vote.py), MIN_OPEN_HOURS (24),
REVIEW_VOTE_STATE (a JSON file kept between passes: reports unchanged since the last pass are skipped),
REVISIT_HOURS (6: re-read an unchanged report anyway, e.g. a confirmer's account got old enough),
AUTHORS_BACKOFF_MAX_HOURS (24: longest wait before retrying a report whose proof authors could not be read),
READ_AHEAD (4: concurrent comment reads outside the priority queue, 1 = one at a time),
WRITE_GAP (1.0 s between two writes), MAX_WRITES (200 writes per pass; GitHub's secondary limit on content
creation is about 500 per hour, shared by everything that uses the token) and MAX_SECONDS (0 = none: stop the pass
cleanly after that many seconds, before an outer time limit kills it), FLUSH_EVERY (0 = no count limit: commit after
that many waiting findings) and FLUSH_SECONDS (commit what waited that long; 0 = off. Default: off when MAX_SECONDS is
set, so a time-bound pass makes ONE commit at its end; 900 otherwise).

Recorded findings are written to main together (1 Dec: one commit per finding made ~90 pushes an hour, and every push
to main makes GitHub recompute the test merge of every open pull request): a finding that meets every condition waits
in the pass, and what is left at the end of the pass (or FLUSH_EVERY of them, or what FLUSH_SECONDS gathered, when
set) goes into ONE commit (Git Data API: one tree, one commit, one fast-forward of main; if main moved, the files are
read again and the findings applied to them again). Main moves 10-130 times an hour, so that retry is common: the writes
for all COMMIT_ATTEMPTS attempts are kept from the moment a finding waits. Only then is each report told and closed. A
pass cut before that records nothing of what waited: the next pass decides those reports again. A report whose finding
is already on main under its own issue number (a pass cut between the commit and the close) is told and closed.

Order of a pass (30 Nov: passes inside the merger were cut by their time limit and a report that had met every
condition at 12:13 waited for its turn in a ~2,000-report round-robin): first the reports that can be decided now
(24 h window open and enough comments for the confirmations, unless the last read found too few confirmations and
nothing changed since), then never-tallied ones, then labeled ones changed since their last read, then the rest,
least recently read first. Within "can be decided now": reports already counted with enough confirmations, then the
ones read before (least recently read first) and the never-read ones (oldest first), taken in turn, so neither group
waits for the whole of the other. The number of comments does not rank a report: sorting on it left quiet reports
unread behind busy ones for as long as the busy ones kept coming back.

A read that fails is stamped with its time, so the report goes to the back of its queue instead of the front of every
pass (one already counted with enough confirmations keeps its place in that first group). Two consecutive errors
on the same revision put it behind other candidates. Unreadable proof authors back off for that proof only (2 h, doubling
to AUTHORS_BACKOFF_MAX_HOURS). A report is rechecked before each commit attempt or recovery of an interrupted close.

Reports that can be decided now are read live, LIVE_READS at a time (default 2; 1 reads each on its turn): the comments
of the next one or more are read while one is decided, so they are at most LIVE_READS - 1 reports old when counted.
Decisions and writes stay one at a time. A finding is recorded only if its issue and comments, read again just before
the commit (still_stands), are the ones it was decided on. The last line of a pass gives the numbers to compare settings.
"""
import base64
import datetime as dt
import json
import os
import re
import sys
import threading
import time
import urllib.parse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("MIN_ACCOUNT_DAYS", "60")
import proposal_check  # noqa: E402
import proposal_vote as pv  # noqa: E402  (api, qualifies, ts, NOW, REPO, DRY)
from read_ahead import ReadAhead  # noqa: E402

REPO, DRY, api = pv.REPO, pv.DRY, pv.api
CONFIRMS = int(os.environ.get("CONFIRMS", "2"))
MIN_OPEN_HOURS = int(os.environ.get("MIN_OPEN_HOURS", "24"))
MARK = "<!-- review-report-tally -->"
LABEL, HOLD = "review-report", "review-hold"
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
CR_PATH = "content/community_review.json"
SE_PATH = "data/settled_elsewhere/community_reports.json"
STATE_PATH = os.environ.get("REVIEW_VOTE_STATE", "")
REVISIT_HOURS = float(os.environ.get("REVISIT_HOURS", "6"))
AUTHORS_BACKOFF_MAX_HOURS = float(os.environ.get("AUTHORS_BACKOFF_MAX_HOURS", "24"))
READ_AHEAD = int(os.environ.get("READ_AHEAD", "4"))
LIVE_READS = int(os.environ.get("LIVE_READS", "2"))   # comment lists of decidable reports read at the same time
WRITE_GAP = float(os.environ.get("WRITE_GAP", "1.0"))
MAX_WRITES = int(os.environ.get("MAX_WRITES", "200"))
MAX_SECONDS = float(os.environ.get("MAX_SECONDS", "0"))
# 1 Dec, second round: FLUSH_EVERY=25 and FLUSH_SECONDS=300 still allowed ~4-5 commits per 20-minute merger pass. The
# merger (MAX_SECONDS=1200, every 30 min) and proposals.yml (MAX_SECONDS=900) are time-bound and stop early enough to
# commit (see main), so by default a pass makes one commit at its end: at most 2 an hour from the merger. The write
# budget (MAX_WRITES, with 3 per commit attempt + 2 per waiting finding reserved) bounds how many findings one commit
# can hold.
FLUSH_EVERY = int(os.environ.get("FLUSH_EVERY", "0"))
FLUSH_SECONDS = float(os.environ.get("FLUSH_SECONDS", "0" if MAX_SECONDS else "900"))
SAVE_EVERY = 25  # reports processed between two saves of the state
# Tries at the one commit (tree, commit, ref: 3 writes each). Main moves 10-130 times an hour (the merger, [batch]
# pushes, people), so the ref update often finds main moved and the commit is redone at the new head. The writes for
# every attempt are reserved while findings wait: a pass that ends on its write budget can still use all of them,
# instead of dropping everything it gathered on the first conflict.
COMMIT_ATTEMPTS = 4


class WriteBudget(Exception):
    """MAX_WRITES reached: stop the pass; the reports left are taken first by the next one."""


_writes = {"n": 0, "last": 0.0, "reserve": 0}
_throttled = threading.Event()  # shared by comment reads and final checks in this pass
PENDING = []   # findings that met every condition, waiting for the next commit (flush)
_ahead = None  # the pass's ReadAhead of comment lists (main)
_live = None   # the same for the reports that can be decided now (LIVE_READS)


def fetch_comments(num):
    return api(f"repos/{REPO}/issues/{num}/comments?per_page=100", paginate=True) or []


def comments_of(num):
    reads = _live if _live and num in _live.at else _ahead
    return reads.get(num) if reads else fetch_comments(num)


def write(path, method, body, reserved=False):
    """A content-creating call (POST/PATCH/PUT), spaced by WRITE_GAP and capped at MAX_WRITES per pass. The writes kept
    for the findings waiting in PENDING (their commit, comment and close) are not available to other calls; those
    reserved writes themselves are never refused (a recorded finding is always told and closed)."""
    if not reserved and _writes["n"] + _writes["reserve"] >= MAX_WRITES:
        raise WriteBudget()
    wait = _writes["last"] + WRITE_GAP - time.monotonic()
    if wait > 0:
        time.sleep(wait)
    if _throttled.is_set():  # a speculative read may have failed during the write gap
        raise RuntimeError("HTTP 429 on an earlier read")
    _writes["n"] += 1
    try:
        return api(path, method, body)
    finally:
        _writes["last"] = time.monotonic()

KIND_MISSTATED = "does not say what the problem says"
KIND_SETTLED = "already settled elsewhere"
KIND_STEP = "reduction step"
KIND_LOOPHOLE = "only exploits a loophole"
KIND_CONFIRM = "genuinely new"
CTRL = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f​-‏‪-‮⁦-⁩]")
THROTTLED = pv.THROTTLED
NOT_FOUND = re.compile(r"(HTTP|status)\s*404|404 Not Found|Not Found \(HTTP 404\)", re.I)
URL = re.compile(r"https://[A-Za-z0-9.-]+\.[A-Za-z]{2,}(?:/[^\s<>\"'()\[\]`]*)?")


def sections(body):
    """GitHub issue forms render as '### Label' followed by the answer."""
    out, cur = {}, None
    for line in (body or "").splitlines():
        m = re.match(r"^###\s+(.*\S)\s*$", line)
        if m:
            cur = m.group(1).strip().lower()
            out[cur] = []
        elif cur is not None:
            out[cur].append(line)
    return {k: "\n".join(v).strip() for k, v in out.items()}


def clean(s, n):
    s = CTRL.sub("", s or "").replace("_No response_", "").strip()
    s = re.sub(r"```[\s\S]*?```", " [code] ", s)
    s = re.sub(r"[<>]", "", s)  # plain text only, everywhere it is shown
    s = re.sub(r"\s+", " ", s)
    return s[:n].rstrip() + ("…" if len(s) > n else "")


def get_file(path, local=False):
    """(json, sha) of a small file on main, or ({}, None) when it does not exist. local: read main's checkout instead
    (sha None), for the "already recorded?" pre-checks; the commit reads the files again from main's tree (files_in).
    13 Dec: these reads, one or two per report, drew all of the pass's 1,272 git-backend 429s."""
    if local:
        try:
            with open(os.path.join(ROOT, path), encoding="utf-8") as fh:
                data = json.load(fh)
            return (data if isinstance(data, dict) else {}), None
        except FileNotFoundError:
            return {}, None
    try:
        r = api(f"repos/{REPO}/contents/{urllib.parse.quote(path)}?ref=main")
    except RuntimeError as e:
        if NOT_FOUND.search(str(e)):
            return {}, None
        raise
    b = r
    if r.get("encoding") == "none":   # over 1 MB (community_review.json, 22 Dec) the contents API leaves the text out
        b = api(f"repos/{REPO}/git/blobs/{r['sha']}")
    return json.loads(base64.b64decode(b["content"]).decode("utf-8")), r["sha"]


def records(path, pid, keys):
    """The JSON of CR_PATH / SE_PATH for the "already recorded?" pre-checks: main's checkout when `pid` is under none of
    `keys` there (a stale miss is safe: the commit reads main's tree again and apply_finding decides), else main itself
    through the API (a stale hit would close or answer a report on an entry no longer on main)."""
    data, _ = get_file(path, local=True)
    if any(pid in (data.get(k) or {}) for k in keys):
        data, _ = get_file(path)
    return data


def put_file(path, data, sha, message):
    body = {"message": message, "branch": "main",
            "content": base64.b64encode((json.dumps(data, ensure_ascii=False, indent=1) + "\n").encode()).decode()}
    if sha:
        body["sha"] = sha
    write(f"repos/{REPO}/contents/{urllib.parse.quote(path)}", "PUT", body)


def exists_on_main(path):
    # main's checkout first (13 Dec: one contents read per report went to GitHub's throttled git backend). A file in the
    # checkout was on main when it was taken; a proof is not removed from main, so only an absent one is asked again.
    if os.path.isfile(os.path.join(ROOT, path)):
        return True
    try:
        api(f"repos/{REPO}/contents/{urllib.parse.quote(path)}?ref=main")
        return True
    except RuntimeError as e:
        # only a 404 means absent: a throttled or failed read must not route a finding (13 Dec review), it stops the pass
        if NOT_FOUND.search(str(e)):
            return False
        raise


UNNAMED = frozenset({"?"})   # proof_authors(): read, but some author has no GitHub login


def proof_authors(pid):
    """GitHub logins of every commit author of proofs/<pid>.lean on main (the solver and anyone who replaced the proof).
    None when it cannot be read: a check is then not recorded this time. UNNAMED when an author cannot be named: the
    community cannot check that proof, because one of the voters could be its author."""
    try:
        cs = api(f"repos/{REPO}/commits?sha=main&path={urllib.parse.quote('proofs/' + pid + '.lean')}&per_page=100",
                 paginate=True) or []
    except RuntimeError as e:
        if THROTTLED.search(str(e)):
            raise   # stops the pass (13 Dec)
        return None
    out = set()
    for c in cs:
        login = ((c.get("author") or {}).get("login") or "").lower()
        if login and not login.endswith("[bot]"):
            out.add(login)
            continue
        if login != "github-actions[bot]" or not (c.get("commit") or {}).get("message", "").startswith("[site] "):
            return UNNAMED   # a "Receipt:" line in a contributor's own commit names whoever they like
        # a [site] landing is the bot's commit: its "Receipt:" line for this file names the submitter
        who = re.findall(rf"^Receipt: \d+ proofs/{re.escape(pid)}\.lean (\S+)",
                         (c.get("commit") or {}).get("message") or "", re.M)
        if not who:
            return UNNAMED
        out |= {w.lower().lstrip("@") for w in who}
    return out or None


def maintainer_reviewed():
    try:
        r = json.load(open(os.path.join(ROOT, "content", "open_review.json"), encoding="utf-8"))
        return {k: set(r.get(k, {})) for k in ("confirmed", "flagged", "known")}
    except Exception:
        return {"confirmed": set(), "flagged": set(), "known": set()}


def comment(num, body, cs=None, reserved=False):
    """Writes or updates the report's tally. True when a new comment was added (the report's comment count grew)."""
    if DRY:
        print(f"--- #{num} ---\n{body}\n")
        return
    if cs is None:
        cs = comments_of(num)
    mine = [c for c in cs if MARK in (c.get("body") or "") and c["user"]["login"] == "github-actions[bot]"]
    if mine:
        if mine[-1]["body"] != body:
            write(f"repos/{REPO}/issues/comments/{mine[-1]['id']}", "PATCH", {"body": body}, reserved)
    else:
        write(f"repos/{REPO}/issues/{num}/comments", "POST", {"body": body}, reserved)
        return True


def files_in(tree, paths):
    """{path: its JSON} for the given small files in the git tree `tree` ({} for a file that tree does not have). Whether
    a file exists is read from the tree itself (the trees of its directories), never inferred from a 404: a spurious
    404 used to read as "absent", and the commit then wrote a fresh file over the real one, wiping its flags and
    reviewer credits. Any error raises, and the attempt is made again."""
    listings, out = {}, {}

    def entries(sha):
        if sha not in listings:
            t = api(f"repos/{REPO}/git/trees/{sha}")
            if not isinstance(t, dict) or not isinstance(t.get("tree"), list) or t.get("truncated"):
                raise RuntimeError(f"tree {sha}: unreadable or truncated")
            listings[sha] = {e["path"]: e for e in t["tree"]}
        return listings[sha]

    for path in paths:
        sha, data, parts = tree, {}, path.split("/")
        for i, name in enumerate(parts):
            e = entries(sha).get(name)
            if e is None:
                break   # not in this tree: the file does not exist yet
            if i < len(parts) - 1:
                if e.get("type") != "tree":
                    raise RuntimeError(f"{'/'.join(parts[:i + 1])} is not a directory")
                sha = e["sha"]
            else:
                if e.get("type") != "blob":
                    raise RuntimeError(f"{path} is not a file")
                b = api(f"repos/{REPO}/git/blobs/{e['sha']}")
                data = json.loads(base64.b64decode(b["content"]).decode("utf-8"))
                if not isinstance(data, dict):
                    raise RuntimeError(f"{path} is not a JSON object")
        out[path] = data
    return out


def own_entry(e, f):
    return isinstance(e, dict) and str(e.get("issue", "")) in (str(f["num"]), f"https://github.com/{REPO}/issues/{f['num']}")


def apply_finding(data, f):
    """Adds a waiting finding to the file's JSON as it is at the head being written. An entry already there is kept,
    never overwritten; when another report's finding (or a conflicting one) got there first, this finding is left out
    and False returned (the report stays open; the next pass tells it). True when the finding stands under its own
    issue: "added" (written now) or "own" (already there under its own issue); None when left out."""
    pid = f["pid"]
    if f["path"] == SE_PATH:
        cur = data.get("entries", {}).get(pid)
        if cur is not None:
            return "own" if own_entry(cur, f) else None
        data.setdefault("about", "Problems reported as already settled, checked by maintainers or by a community vote (tools/review_vote.py).")
        data.setdefault("entries", {})[pid] = f["entry"]
        return "added"
    cur = data.get(f["state"], {}).get(pid)
    if cur is not None:
        return "own" if own_entry(cur, f) else None
    if pid in data.get("flagged", {}) or pid in data.get("known", {}):
        return None   # a finding against it got there first (as process() refuses at decision time)
    if f["state"] != "checked":
        data.setdefault("about", "Statement reviews decided by a community vote (tools/review_vote.py). Read together with content/open_review.json, which takes precedence.")
        data.setdefault("flagged", {})
        data.setdefault("known", {})
    data.setdefault(f["state"], {})[pid] = f["entry"]
    return "added"


def commit_message(found):
    if len(found) == 1:
        f = found[0]
        return f"Community review: {f['pid']} {f['what']} (issue {f['num']})"
    nums = [str(f["num"]) for f in found]
    return (f"Community review: {len(found)} outcomes (issues {', '.join(nums[:12])}{', ...' if len(nums) > 12 else ''})\n\n"
            + "\n".join(f"{f['pid']} {f['what']} (issue {f['num']})" for f in found))


def commit_findings(found):
    """ONE commit on main holding the findings in `found` (Git Data API, a fast-forward of main, never forced). If main
    moved meanwhile, the files are read again at the new head and the findings applied again. Returns the findings that
    stand on main under their own issue afterwards (none when the commit failed). An attempt after the first is made
    only while the write budget still holds it and the comments and closes owed; process() reserves the writes of all
    COMMIT_ATTEMPTS attempts, so that holds for each of them."""
    for attempt in range(COMMIT_ATTEMPTS):
        if attempt and _writes["n"] + 3 + 2 * len(found) > MAX_WRITES:
            print(f"write budget: no further attempt to commit {len(found)} findings (decided again next pass)")
            return []
        # A hold or vote can change during the backoff after a failed ref update.
        with ThreadPoolExecutor(max(1, LIVE_READS)) as pool:
            found = [f for f, ok in zip(found, pool.map(still_stands, found)) if ok]
        if not found or _throttled.is_set():
            return []
        try:
            head = api(f"repos/{REPO}/git/ref/heads/main")["object"]["sha"]
            tree = api(f"repos/{REPO}/git/commits/{head}")["tree"]["sha"]
            entries, standing, added = [], [], []
            paths = sorted({f["path"] for f in found})
            current = files_in(tree, paths)   # read from the very tree the commit is built on
            for path in paths:
                data, changed = current[path], False
                for f in found:
                    if f["path"] != path:
                        continue
                    how = apply_finding(data, f)
                    if how:
                        standing.append(f)
                    if how == "added":
                        added.append(f)
                        changed = True
                if changed:
                    entries.append({"path": path, "mode": "100644", "type": "blob",
                                    "content": json.dumps(data, ensure_ascii=False, indent=1) + "\n"})
            if not added:
                return standing   # each is already on main under its own issue, or another got there first
            new_tree = write(f"repos/{REPO}/git/trees", "POST", {"base_tree": tree, "tree": entries}, True)["sha"]
            new = write(f"repos/{REPO}/git/commits", "POST",
                        {"message": commit_message(added), "tree": new_tree, "parents": [head]}, True)["sha"]
            write(f"repos/{REPO}/git/refs/heads/main", "PATCH", {"sha": new, "force": False}, True)
            return standing
        except Exception as e:  # main moved (not a fast-forward) or GitHub failed: read again, apply again
            print(f"commit of {len(found)} findings, attempt {attempt + 1} of {COMMIT_ATTEMPTS}: {e}")
            if THROTTLED.search(str(e)):
                _throttled.set()
                return []
            if attempt + 1 < COMMIT_ATTEMPTS:
                time.sleep(5 * (attempt + 1))
    return []


def still_stands(f):
    """The report just before the commit is as it was decided: open, not held, same text, same comments. Findings wait
    for the end of the pass (up to MAX_SECONDS), and an objection posted meanwhile must block."""
    if _throttled.is_set():
        return False
    try:
        i = api(f"repos/{REPO}/issues/{f['num']}")
        if (_throttled.is_set() or i["state"] != "open" or HOLD in {l["name"] for l in i["labels"]}
                or i.get("body") != f["body"]):
            return False
        seen = lambda x: [(c.get("id"), c.get("body")) for c in x]
        return seen(fetch_comments(f["num"])) == seen(f["allc"])
    except Exception as e:
        if THROTTLED.search(str(e)):
            _throttled.set()
        print(f"#{f['num']}: not read again before the commit: {e}")
        return False


def flush():
    """Writes the waiting findings in one commit, then tells and closes each report whose finding stands on main under
    its own issue. Returns (landed, finalized) issue numbers: landed are on main; finalized were also told and closed.
    A report not finalized is decided again by the next pass (which closes it if its finding is on main)."""
    found = PENDING.copy()
    PENDING.clear()
    if not found or _throttled.is_set():
        _writes["reserve"] = 0
        return [], []
    landed, finalized = [], []
    try:
        standing = commit_findings(found)
        _writes["reserve"] = 2 * len(standing)  # the commit's writes are spent; the comments and closes are still owed
        landed = [f["num"] for f in standing]
        for f in standing:
            try:
                finish(f["num"], f["done_text"], f["allc"])
                finalized.append(f["num"])
            except Exception as e:  # on main: the next pass finds it under this issue and closes it
                print(f"#{f['num']}: recorded, but telling or closing failed: {e}")
                if THROTTLED.search(str(e)):
                    _throttled.set()
                    break
            _writes["reserve"] = max(0, _writes["reserve"] - 2)
        left = [f["num"] for f in found if f not in standing]
        print(f"{len(standing)} of {len(found)} findings on main after one commit" +
              (f"; not recorded (decided again next pass): {left}" if left else ""))
    finally:
        _writes["reserve"] = 0
    return landed, finalized


def finish(num, text, allc):
    comment(num, text, allc, reserved=True)
    write(f"repos/{REPO}/issues/{num}", "PATCH", {"state": "closed", "state_reason": "completed"}, True)


def target(sec):
    return clean(sec.get("problem or step id", ""), 200).strip("` "), sec.get("finding", "").lower()


def tallied(allc, pid):
    """From the bot's last tally of a report: (logins counted there, logins it names as authors of the proof), lower
    case. None without one. They decide only whether the authors must be read again, never a record."""
    mine = [c["body"] for c in allc if MARK in (c.get("body") or "") and (c.get("user") or {}).get("login") == "github-actions[bot]"]
    # The reporter can edit the problem ID. An author's exclusion applies only to that proof.
    if not mine or f"\n- Problem: `{pid}` " not in mine[-1] or "\n- Confirmations: " not in mine[-1]:
        return None
    counted = " ".join(re.findall(r"^- (?:Confirmations|Objections): (.*)$", mine[-1], re.M))
    names = lambda x: {n.lower() for n in x}
    return (names(re.findall(r"@([A-Za-z0-9-]+)", counted)),
            names(re.findall(r"@([A-Za-z0-9-]+) \(authored the proof\)", mine[-1])))


def process(issue, ids, reviewed):
    num, reporter = issue["number"], issue["user"]["login"]
    labels = {l["name"] for l in issue.get("labels", [])}
    if LABEL not in labels and not DRY:
        try:
            write(f"repos/{REPO}/issues/{num}/labels", "POST", {"labels": [LABEL]})
        except RuntimeError as e:
            if THROTTLED.search(str(e)):
                raise   # stops the pass (13 Dec)
    sec = sections(issue.get("body"))
    pid, finding = target(sec)
    evidence = sec.get("evidence", "")
    head = [MARK, "**Community check of this review report**\n"]
    how = (f"How it works: established contributors ({pv.rule_text()}; "
           "other than the reporter) check the evidence and post a comment whose line starts with `/confirm` (then what you "
           "checked), or `/object` with a reason. Open reports needing a check: https://github.com/" + REPO +
           "/issues?q=is%3Aissue+is%3Aopen+in%3Atitle+%22Review%3A%22 . "
           f"With {CONFIRMS} confirmations, no objection and {MIN_OPEN_HOURS} h open, the finding is recorded and credited "
           "automatically. A confirmation that a result is new is recorded as *checked by the community, awaiting maintainer "
           "sign-off*: nothing is ever marked solved by this vote, and authors of the proof are not counted.")
    if not sec:
        comment(num, "\n".join(head + ["This issue was not made with the Review report form, so it cannot be checked automatically. "
                                       "A maintainer will read it. Form: https://github.com/" + REPO + "/issues/new?template=review-report.yml"]))
        return
    if KIND_STEP in finding:
        enabled = Path(__file__).with_name("step-disproofs-enabled").is_file()
        comment(num, "\n".join(head + [
            f"Submit `proofs/{pid}.lean` with `theorem OMA.disproof : ¬ (OMA.R_<…>.H<k>) := by ...` to refute this hypothesis."
            if enabled else "A maintainer will review this false step. Please link a Lean disproof of the exact hypothesis if available."
        ]))
        return
    check = KIND_CONFIRM in finding
    if not any(k in finding for k in (KIND_MISSTATED, KIND_LOOPHOLE, KIND_SETTLED, KIND_CONFIRM)):
        comment(num, "\n".join(head + ["The Finding field is missing or unknown; please edit the issue with the form's options."]))
        return
    if pid not in ids and re.search(r"\.R\d+\.H\d+$", pid):
        comment(num, "\n".join(head + [f"`{pid}` is a reduction step. Use the false-step finding to report a refuted "
                                       "hypothesis and link the Lean evidence. If the original problem was misstated, report that problem."]))
        return
    if pid not in ids:
        comment(num, "\n".join(head + [f"`{pid or '?'}` is not a problem id of the catalogue (use the id from lefttosolve.com/p/<id>). "
                                       "Edit the issue to fix it."]))
        return
    for state, s in reviewed.items():
        if pid in s:
            comment(num, "\n".join(head + [f"`{pid}` already has a maintainer review ({state}). Disagreements with an existing "
                                           "review are decided by a maintainer, who will read this report."]))
            return

    if check:
        if not exists_on_main(f"proofs/{pid}.lean"):
            comment(num, "\n".join(head + [f"`{pid}` has no accepted proof on main, so there is no result to confirm yet. "
                                           "A statement that is wrong can be reported with the first option of the form."]))
            return

    cmds, allc = {}, []
    if issue.get("comments") != 0:   # the listing already says there is nothing to read
        allc = comments_of(num)
        if _throttled.is_set():
            return "retry"
    for c in allc:
        u = c.get("user") or {}
        if u.get("type") != "User":
            continue
        for line in (c.get("body") or "").splitlines():
            # first word, so "/confirm checked the statement" counts; a quote ("> /confirm") or code does not
            t = (line.strip().lower().split() or [""])[0].rstrip(".,:;")
            if t in ("/confirm", "/object"):
                cmds[u["login"]] = t

    def count(authors):
        confirms, objections, ignored = [], [], []
        for login, cmd in sorted(cmds.items()):
            if login.lower() == reporter.lower():
                continue
            if login.lower() in authors:
                ignored.append(f"@{login} (authored the proof)")
                continue
            # an /object needs only the lighter rule: a stricter rule must not let a contested report through
            ok, why = pv.qualifies(login, strict=cmd == "/confirm")
            if pv.unsure(why):   # never drop a potential objection or keep querying a throttled API
                raise RuntimeError(f"@{login} ({why})")
            if not ok:
                ignored.append(f"@{login} ({why})")
            elif cmd == "/confirm":
                confirms.append(login)
            else:
                objections.append(login)
        return confirms, objections, ignored

    # Who wrote the proof is a git-backend read, the kind GitHub throttles here. It is made whenever it can change what is
    # said or done: at the first tally, for a voter the bot's last tally did not name, and always before a record.
    before = tallied(allc, pid) if check else None
    votes = count(before[1]) if before else None
    if not check:
        votes = count(set())
    elif votes is None or len(votes[0]) >= CONFIRMS or {x.lower() for x in votes[0] + votes[1]} - before[0]:
        authors = proof_authors(pid)
        if authors is None:
            print(f"#{num}: proof authors unreadable, retry later")
            issue["_no_authors"] = pid
            return "retry"
        if authors == UNNAMED:
            print(f"#{num}: an author of {pid} has no GitHub account on record: a maintainer decides")
            comment(num, "\n".join(head + ["An author of this proof on main cannot be matched to a GitHub account, so the vote cannot "
                                           "rule out a check by its own author. A maintainer decides this one."]), allc)
            return
        if reporter.lower() in authors:
            comment(num, "\n".join(head + ["You authored this proof: a check of your own result is not counted. "
                                           "Ask someone else to open the report."]), allc)
            return
        votes = count(authors)
    confirms, objections, ignored = votes
    # for the next pass's order (main): confirmations counted now, whether something blocks until a new comment, and
    # the number of comments listed when they were counted
    issue["_votes"] = {"c": len(confirms), "b": int(bool(objections)), "n": issue.get("comments", 0)}
    hours = (pv.NOW - pv.ts(issue["created_at"])).total_seconds() / 3600
    blockers = []
    if len(confirms) < CONFIRMS:
        blockers.append(f"{len(confirms)} of {CONFIRMS} confirmations")
    if objections:
        blockers.append("objection by " + ", ".join("@" + o for o in objections))
    if hours < MIN_OPEN_HOURS:
        # a fixed date, not "open for N h": the tally text then changes only when votes do (no PATCH every pass)
        ready = (pv.ts(issue["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS)).strftime("%Y-%m-%d %H:%M UTC")
        blockers.append(f"can be recorded from {ready} ({MIN_OPEN_HOURS} h minimum)")
    if HOLD in labels:
        blockers.append("on hold by a maintainer")
    lines = head + [f"- Problem: `{pid}` · reported by @{reporter}",
                    f"- Confirmations: {len(confirms)}/{CONFIRMS}" + (" (" + ", ".join("@" + c for c in confirms) + ")" if confirms else "")]
    if objections:
        lines.append("- Objections: " + ", ".join("@" + o for o in objections))
    if ignored:
        lines.append("- Not counted: " + "; ".join(ignored))
    lines += ["", how, ""]
    if blockers:
        if comment(num, "\n".join(lines + ["Not recorded yet:\n" + "\n".join(f"- {b}" for b in blockers)]), allc):
            # the first tally raises the comment count: without this the next pass took it for a new vote
            issue["_votes"]["p"] = 1
        print(f"#{num}: waiting ({'; '.join(blockers)})")
        return

    issue_url = f"https://github.com/{REPO}/issues/{num}"
    links = list(dict.fromkeys(URL.findall(evidence)))[:6]
    reason = (f"Community review (issue {num}): " + clean(evidence, 1200))
    entry = {"date": pv.NOW.date().isoformat(), "evidence": links + [issue_url], "reason": reason,
             "reporter": reporter, "confirmed_by": confirms, "issue": num}
    has_proof = check or exists_on_main(f"proofs/{pid}.lean")
    if any(f["pid"] == pid for f in PENDING):
        print(f"#{num}: {pid} already waits in this pass under another report: read again next pass")
        return "retry"
    mine = lambda e: isinstance(e, dict) and str(e.get("issue", "")) in (str(num), issue_url)
    done_text = None
    if check:
        path, data = CR_PATH, records(CR_PATH, pid, ("checked", "flagged", "known"))
        state = "checked"
        what = "checked by the community (statement faithful, result new), awaiting maintainer sign-off"
        if mine(data.get("checked", {}).get(pid)):
            done_text = what   # recorded by a pass cut before it closed this report
        elif pid in data.get("flagged", {}) or pid in data.get("known", {}):
            issue["_votes"]["b"] = 1
            comment(num, "\n".join(lines + [f"`{pid}` already has a community finding against it; a maintainer decides."]), allc)
            return
        elif pid in data.get("checked", {}):
            issue["_votes"]["b"] = 1
            comment(num, "\n".join(lines + ["Already recorded."]), allc)
            return
    elif KIND_SETTLED in finding and not has_proof:
        path, data = SE_PATH, records(SE_PATH, pid, ("entries",))
        state = "entries"
        entry = {"reason": reason, "source": (links or [issue_url])[0], "issue": issue_url,
                 "date": entry["date"], "reporter": reporter, "confirmed_by": confirms}
        what = "recorded as settled elsewhere"
        if mine(data.get("entries", {}).get(pid)):
            done_text = what
        elif pid in data.get("entries", {}):
            issue["_votes"]["b"] = 1
            comment(num, "\n".join(lines + ["Already recorded."]), allc)
            return
    else:
        state = "known" if KIND_SETTLED in finding else "flagged"
        path, data = CR_PATH, records(CR_PATH, pid, ("flagged", "known"))
        what = "recorded as " + ("already known" if state == "known" else "mis-stated (the proof does not solve the problem)")
        if mine(data.get(state, {}).get(pid)):
            done_text = what
        elif pid in data.get("flagged", {}) or pid in data.get("known", {}):
            issue["_votes"]["b"] = 1
            comment(num, "\n".join(lines + ["Already recorded."]), allc)
            return
    if DRY:
        print(f"#{num}: would write {path}: {pid} {what}")
        return
    told = "\n".join(lines + [f"**Recorded:** `{pid}` {what}, crediting @{reporter} and "
                              + ", ".join("@" + c for c in confirms) + ". It shows on the site after the next deploy. "
                              "A maintainer can still revert it."])
    if done_text:
        if _writes["n"] + _writes["reserve"] + 2 > MAX_WRITES:
            raise WriteBudget()
        # Recovery bypasses commit_findings, so it needs the same check here.
        if not still_stands({"num": num, "body": issue.get("body"), "allc": allc}):
            return "retry"
        finish(num, told, allc)
        print(f"#{num}: {pid} was already recorded under this report: told and closed")
        return True
    # its commit (with the others waiting; every attempt of it), comment and close together, never a recorded finding
    # left open
    if _writes["n"] + _writes["reserve"] + 2 + (0 if PENDING else 3 * COMMIT_ATTEMPTS) > MAX_WRITES:
        raise WriteBudget()
    PENDING.append({"num": num, "pid": pid, "path": path, "state": state, "entry": entry, "what": what,
                    "done_text": told, "allc": allc, "body": issue.get("body")})
    _writes["reserve"] = 3 * COMMIT_ATTEMPTS + 2 * len(PENDING)
    print(f"#{num}: {pid} {what} (waits for the next commit)")
    return "pending"


def is_report(i):
    return "pull_request" not in i and (i.get("title") or "").startswith(("Review:", "Review report:"))


def list_reports():
    """Open review reports: never-tallied ones (no label yet) oldest first, then every labeled one.
    The labeled set comes from the Issues list API, which (unlike search, 1,000 hits per query: 1,283 labeled open
    reports on 29 Nov) has no cap. Reports opened with the form carry the label from the start, so they are in it too."""
    base = f'repo:{REPO} is:issue is:open in:title "Review:"'
    q = urllib.parse.quote(f"{base} -label:{LABEL}")
    fresh, seen = [], set()
    for page in range(1, 11):
        items = None
        for attempt in range(3):
            try:
                items = pv.search(f"q={q}&per_page=100&page={page}&sort=created&order=asc", read=api)["items"]
                break
            except pv.SearchBudget:
                break
            except Exception as e:
                if THROTTLED.search(str(e)):
                    raise
                print(f"search page {page}: {e}")
                if attempt < 2:
                    time.sleep(20 * (attempt + 1))
        if items is None:
            break
        fresh += [i for i in items if i["number"] not in seen]
        seen.update(i["number"] for i in items)
        if len(items) < 100:
            break
    labeled = api(f"repos/{REPO}/issues?state=open&labels={urllib.parse.quote(LABEL)}&per_page=100"
                  "&sort=created&direction=asc", paginate=True) or []
    labeled = [i for i in labeled if i["number"] not in seen]
    return [i for i in fresh if is_report(i)], [i for i in labeled if is_report(i)]


def load_state():
    if not STATE_PATH:
        return {}
    try:
        with open(STATE_PATH, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def save_state(state):
    if not STATE_PATH or DRY:
        return
    tmp = STATE_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(state, f)
    os.replace(tmp, STATE_PATH)


def unchanged(issue, st):
    """True when the report needs no new read: same updated_at as when it was last processed, its 24 h window did not
    open since then, and it was read less than REVISIT_HOURS ago (qualifications and maintainer reviews change too)."""
    if not st or st.get("u") != issue["updated_at"]:
        return False
    last = pv.ts(st["t"])
    ready = pv.ts(issue["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS)
    if last < ready <= pv.NOW:
        return False
    return (pv.NOW - last).total_seconds() < REVISIT_HOURS * 3600


def decidable(issue, st):
    """True when the report may be recorded on this read: its 24 h window is open, no hold, it has enough comments
    to hold the confirmations (plus the bot's tally once labeled), and the last read did not already find too few
    confirmations or an objection with nothing changed since. A cheap guess from the listing; process() decides."""
    if pv.ts(issue["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS) > pv.NOW:
        return False
    labels = {l["name"] for l in issue.get("labels", [])}
    if HOLD in labels or issue.get("comments", 0) < CONFIRMS + (LABEL in labels):
        return False
    st = st or {}
    n = st.get("n")
    counts = (n, n + st.get("p", 0)) if n is not None else ()   # "p": that read added the tally, one more comment
    if "c" in st and (st.get("u") == issue["updated_at"] or issue.get("comments", 0) in counts):
        # the last read counted the votes and no comment came since (updated_at also moves when the bot edits its tally)
        return st["c"] >= CONFIRMS and not st.get("b")
    if st.get("u") != issue["updated_at"]:
        return True  # never read, or something happened since (a vote, an edit)
    return pv.ts(st["t"]) < pv.ts(issue["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS)  # state from older code


def backing_off(issue, st):
    if not st or not st.get("r") or pv.ts(st["r"]) <= pv.NOW:
        return False
    pid, finding = target(sections(issue.get("body")))
    return pid == st.get("proof") and KIND_CONFIRM in finding


def in_turn(a, b):
    """a[0], b[0], a[1], b[1], ...; what is left of the longer list at the end."""
    n = min(len(a), len(b))
    return [x for pair in zip(a, b) for x in pair] + a[n:] + b[n:]


def order(fresh, labeled, state):
    """(reports in reading order, number of labeled ones skipped as unchanged or backing off, number possibly
    decidable now). Reports that can be decided now first (see the module docstring), then never-tallied ones, then
    labeled ones never read or changed since their last read, then the rest least recently read first, so a pass cut by
    its time limit or by MAX_WRITES does not starve the same reports."""
    st = lambda i: state.get(str(i["number"]))
    fresh = [i for i in fresh if not backing_off(i, st(i))]
    todo = [i for i in labeled if not backing_off(i, st(i)) and not unchanged(i, st(i))]
    read_then_age = lambda i: ((st(i) or {}).get("t", ""), i["created_at"])
    confirmed, again, never, retry = [], [], [], []
    for i in fresh + todo:
        s = st(i)
        if not decidable(i, s):
            continue
        if not s:
            never.append(i)
        elif s.get("repeat") and s.get("error") == i["updated_at"]:
            retry.append(i)
        elif s.get("c", 0) >= CONFIRMS and not s.get("b"):
            confirmed.append(i)
        else:
            again.append(i)
    now = sorted(confirmed, key=read_then_age)
    now += in_turn(sorted(again, key=read_then_age), sorted(never, key=lambda i: i["created_at"]))
    now += sorted(retry, key=read_then_age)
    first = {i["number"] for i in now}
    last_read = lambda i: (st(i) or {}).get("t", "")
    changed = sorted((i for i in todo if i["number"] not in first and (st(i) or {}).get("u") != i["updated_at"]),
                     key=last_read)
    first |= {i["number"] for i in changed}
    rest = sorted((i for i in todo if i["number"] not in first), key=last_read)
    return now + [i for i in fresh if i["number"] not in first] + changed + rest, len(labeled) - len(todo), len(now)


def main():
    start = time.monotonic()
    pv.SEARCH_UNTIL = start + MAX_SECONDS if MAX_SECONDS else None
    try:
        fresh, labeled = list_reports()
    except RuntimeError as e:
        if not THROTTLED.search(str(e)):
            raise
        # A partial listing cannot tell us which waiting reports are still open.
        print(f"GitHub throttled the listing: {e}")
        return
    state = load_state()
    open_now = {str(i["number"]) for i in fresh + labeled}
    state = {k: v for k, v in state.items() if k in open_now}
    found, skipped, n_now = order(fresh, labeled, state)
    print(f"{len(fresh)} never-tallied, {len(labeled)} labeled reports, {skipped} unchanged or backing off skipped, "
          f"{n_now} possibly decidable now (read first)")
    if not found:
        save_state(state)
        return
    # A late 429 can cancel the same waiting findings every pass. Give them a pass of their
    # own, without speculative reads of the rest. Re-decide from scratch, never replay votes.
    recovery = [i for i in found[:n_now] if state.get(str(i["number"]), {}).get("pending")]
    if recovery:
        found, n_now = recovery, len(recovery)
        print(f"retrying {n_now} waiting reports after throttling")
    ids, _ = proposal_check.known_catalogue()
    reviewed = maintainer_reviewed()
    wrote = done = 0
    waiting = {}       # issue number -> its state entry, saved once its finding is on main
    first_wait = None  # when the oldest waiting finding was decided

    # A speculative read may be discarded (e.g. unavailable proof authors). Do not lose a 429 with it.
    _throttled.clear()

    def read(num):
        if _throttled.is_set():
            raise RuntimeError("HTTP 429 on an earlier comment read")
        try:
            return fetch_comments(num)
        except RuntimeError as e:
            if THROTTLED.search(str(e)):
                _throttled.set()
            raise

    # Likely decisions get one live read each, a small batch at a time. Overlap the remaining backlog.
    global _ahead, _live
    _live = ReadAhead(read, [i["number"] for i in found[:n_now] if i.get("comments") != 0], LIVE_READS)
    _ahead = ReadAhead(read, [i["number"] for i in found[n_now:] if i.get("comments") != 0], READ_AHEAD)
    now_done, now_s, begun = 0, 0.0, time.monotonic()   # reports of the first group taken, and the time they took

    def remember(it):
        # updated_at as listed: if this pass wrote the tally, the next pass reads the report once more and
        # finds nothing to change, after which it is skipped until someone touches it
        state[str(it["number"])] = {"u": it["updated_at"], "t": pv.NOW.strftime("%Y-%m-%dT%H:%M:%SZ"),
                                    **it.get("_votes", {})}

    def failed(it):
        # No "u": read again. Keep enough votes for priority, never for recording.
        key = str(it["number"])
        entry = {"t": pv.NOW.strftime("%Y-%m-%dT%H:%M:%SZ")}
        prev = state.get(key, {})
        votes = it.get("_votes") or prev
        if votes.get("c", 0) >= CONFIRMS:   # one blip must not send a decidable report behind the whole backlog
            entry.update({k: votes[k] for k in ("c", "b", "n", "p") if k in votes})
        if it.get("_no_authors"):
            entry["proof"] = it["_no_authors"]
            entry["f"] = 1 + (prev.get("f", 0) if prev.get("proof") == entry["proof"] else 0)
            wait = min(2 ** min(entry["f"], 10), AUTHORS_BACKOFF_MAX_HOURS)
            entry["r"] = (pv.NOW + dt.timedelta(hours=wait)).strftime("%Y-%m-%dT%H:%M:%SZ")
        else:
            entry["error"] = it["updated_at"]
            if prev.get("error") == entry["error"]:
                entry["repeat"] = True
        state[key] = entry

    def commit_waiting():
        nonlocal wrote, first_wait
        if PENDING and _live:  # mid-pass: avoid stacking final checks on top of speculative reads
            _live.drain()
            _ahead.drain()
        landed, finalized = flush()
        # On repeated throttling shrink the recovery group. Even the rest keep their
        # place in the normal queue, with no updated_at to suppress the next read.
        retry = len(waiting) // 2 if recovery else len(waiting)
        for index, num in enumerate(waiting):
            if num in finalized:
                remember(waiting[num])
            else:
                # decided but not on main: no "u", so it is read again, and with its votes, so it is read first
                state[str(num)] = {"t": "", **waiting[num].get("_votes", {})}
                if _throttled.is_set() and index < retry:
                    state[str(num)]["pending"] = True
        wrote += len(landed)
        waiting.clear()
        first_wait = None
        save_state(state)

    try:
        for k, it in enumerate(found):
            if PENDING and FLUSH_SECONDS and time.monotonic() - first_wait >= FLUSH_SECONDS:
                commit_waiting()
            if _throttled.is_set():
                print("GitHub throttled a read: the rest waits for the next pass")
                break
            # stop in time to read again, commit, tell and close what waits (about 6 s a finding, 60 s for the commit and its
            # retries: 5 + 10 + 15 s of backoff between the attempts)
            reserve = (60 + 6 * len(PENDING)) if PENDING else 0
            pv.SEARCH_UNTIL = start + MAX_SECONDS - reserve if MAX_SECONDS else None
            if MAX_SECONDS and time.monotonic() - start > MAX_SECONDS - reserve:
                print(f"time budget of {MAX_SECONDS:.0f} s reached after {k} reports: the rest waits for the next pass")
                break
            if k < n_now:
                now_done = k + 1
            elif not now_s:
                now_s = time.monotonic() - begun
            if recovery:
                state[str(it["number"])].pop("pending", None)
            try:
                r = process(it, ids, reviewed)
            except WriteBudget:
                raise
            except Exception as e:
                print(f"#{it['number']}: error {e}")
                if THROTTLED.search(str(e)):
                    _throttled.set()
                    print("GitHub is throttling this repository: the rest waits for the next pass")
                    break
                r = "retry"
            if r == "pending":
                waiting[it["number"]] = it
                first_wait = first_wait or time.monotonic()
                if FLUSH_EVERY and len(PENDING) >= FLUSH_EVERY:
                    commit_waiting()
                continue
            wrote += r is True
            if r == "retry":
                failed(it)
            else:
                remember(it)
                done += 1
            if (k + 1) % SAVE_EVERY == 0 or k + 1 == n_now:  # a pass cut by the job's time limit keeps what it read
                save_state(state)
    except WriteBudget:
        print(f"write budget of {MAX_WRITES} reached: the rest waits for the next pass")
    finally:
        _live.close(wait=True)
        _ahead.close(wait=True)
        _live = _ahead = None
        now_s = now_s or time.monotonic() - begun
    commit_waiting()
    save_state(state)
    print(f"{done} reports read, {wrote} recorded, {_writes['n']} writes, {time.monotonic() - start:.0f} s")
    if n_now:
        print(f"decidable: {now_done} of {n_now} taken in {now_s:.0f} s, LIVE_READS={LIVE_READS}"
              + (", throttled" if _throttled.is_set() else ""))
    if wrote and not DRY and not _throttled.is_set():
        try:
            api(f"repos/{REPO}/actions/workflows/deploy-cloudflare.yml/dispatches", "POST", {"ref": "main"})
        except RuntimeError as e:
            print(f"deploy dispatch failed: {e}")


if __name__ == "__main__":
    main()
