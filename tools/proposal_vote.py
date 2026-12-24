#!/usr/bin/env python3
"""Community vote on problem proposals. Trusted stage: run from main by .github/workflows/proposals.yml.

It never checks out or runs pull request code: it reads the proposed file through the GitHub API (as a blob) and
validates it with tools/proposal_check.py from main.

A pull request titled "Problem proposal: ..." that adds exactly one file content/proposals/<id>.json is merged when
  - the file passes tools/proposal_check.py (schema, no HTML, not already listed, proposer = author);
  - at least APPROVALS reviewers approved the current head commit, each one qualified to vote (qualifies(), the same
    rule for tools/review_vote.py) and not the author;
  - no reviewer qualified to object (qualifies(login, strict=False)) has a latest review that requests changes (an
    objection blocks until it is withdrawn or answered);
  - the pull request has been open at least MIN_OPEN_HOURS (time for objections);
  - it is not a draft and has no "proposal-hold" label (the maintainer's veto).
Each run updates one status comment on the pull request with the tally.

Who may approve or confirm (qualifies(login), strict). A user account, not a bot, that is one of
  - listed in .github/trusted-reviewers (one login per line, kept by the maintainers: reviewers such as mathematicians
    who check results without submitting proofs);
  - a maintainer (write access), with an account at least MIN_ACCOUNT_DAYS old;
  - an established contributor: account at least MIN_ACCOUNT_DAYS old, with pull requests merged here on at least
    MIN_MERGED_DAYS different days (UTC), the first of them at least MIN_FIRST_MERGE_DAYS ago.
Who may object (qualifies(login, strict=False)): the same, except that one merged pull request here is enough for a
contributor (the rule before 1 Dec). A stricter rule must never make it easier to record or merge something over an
objection, and a fake objector can only delay an item, which a maintainer can still decide.
Why more than "one merged pull request" for a confirmation (1 Dec): with about 83k pull requests merged by automation,
one merged proof costs minutes, so one person could fill many old accounts with one merge each and outvote everyone (a
Sybil attack). Merges spread over several days, the first some days back, make each extra voter cost planning across
days instead of minutes. Anyone else a maintainer trusts goes in .github/trusted-reviewers.
The defaults (MIN_MERGED_DAYS 2, MIN_FIRST_MERGE_DAYS 3) fit a repository whose first merge was on 26 Nov 2026: higher
values would leave no contributor able to confirm or approve, and freeze the community vote. Raise them (for example
to 3 and 30) once the repository has merged for a few months and the regular reviewers meet the higher values: check
the "Not counted" lines of the open tallies first, or list those reviewers in .github/trusted-reviewers.

Order of a pass (the merger gives it 300 s, far less than reading every open pull request takes, and oldest-first
reached the same ~60 each time): pull requests with enough approvals, then ones changed since their last read, then
never read (already tallied first), then the rest least recently read first; refused merges last. A pull request
unchanged since its last read is skipped for REVISIT_HOURS unless a tally is still owed and the pass can write it.
All of this is from PROPOSAL_VOTE_STATE; losing that file only costs reads.
Nothing in the state decides a merge: that always comes from reads made just before it.

Env: GH_TOKEN, REPO (owner/name). Optional: DRY_RUN=1 (report only), APPROVALS, MIN_ACCOUNT_DAYS (60),
MIN_MERGED_DAYS (2), MIN_FIRST_MERGE_DAYS (3), MIN_OPEN_HOURS, PROPOSAL_VOTE_STATE (a JSON file kept between passes),
REVISIT_HOURS (6), MAX_SECONDS (0 = none: stop cleanly before an outer time limit, keeping the state and starting the
deploy), MAX_WRITES (100 label and comment writes a pass; merges are not counted), WRITE_GAP (1.0 s between them),
READ_AHEAD (4 pull requests read in parallel; 1 turns it off), SEARCH_PER_MINUTE (25 listing and voter searches per process).
"""
import base64
import datetime as dt
import json
import os
import re
import signal
import subprocess
import sys
import threading
import time
import urllib.parse

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import proposal_check  # noqa: E402
import writeup_check  # noqa: E402
from read_ahead import ReadAhead  # noqa: E402

REPO = os.environ["REPO"]
DRY = os.environ.get("DRY_RUN") == "1"
APPROVALS = int(os.environ.get("APPROVALS", "3"))
MIN_ACCOUNT_DAYS = int(os.environ.get("MIN_ACCOUNT_DAYS", "60"))
# low while the repository is young (first merge 26 Nov 2026); raise them later, see the module docstring
MIN_MERGED_DAYS = int(os.environ.get("MIN_MERGED_DAYS", "2"))
MIN_FIRST_MERGE_DAYS = int(os.environ.get("MIN_FIRST_MERGE_DAYS", "3"))
TRUSTED_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".github", "trusted-reviewers")
MIN_OPEN_HOURS = int(os.environ.get("MIN_OPEN_HOURS", "48"))
MARK = "<!-- problem-proposal-tally -->"
LABEL = "problem-proposal"
HOLD = "proposal-hold"
NOW = dt.datetime.now(dt.timezone.utc)
STATE_PATH = os.environ.get("PROPOSAL_VOTE_STATE", "")
REVISIT_HOURS = float(os.environ.get("REVISIT_HOURS", "6"))
MAX_SECONDS = float(os.environ.get("MAX_SECONDS", "0"))
MAX_WRITES = int(os.environ.get("MAX_WRITES", "100"))
WRITE_GAP = float(os.environ.get("WRITE_GAP", "1.0"))
READ_AHEAD = int(os.environ.get("READ_AHEAD", "4"))
SAVE_EVERY = 25  # pull requests processed between two saves of the state
THROTTLED = re.compile(r"gitmon refuses|fail-fast:network|(HTTP|status)\s*429|429 Too Many Requests|haproxy|secondary rate limit|API rate limit", re.I)


def api(path, method="GET", fields=None, paginate=False):
    cmd = ["gh", "api", "-X", method, path, "-H", "Accept: application/vnd.github+json"]
    if paginate:
        cmd += ["--paginate", "--slurp"]
    inp = None
    if fields is not None:
        cmd += ["--input", "-"]
        inp = json.dumps(fields)
    r = subprocess.run(cmd, input=inp, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"{method} {path}: {r.stderr.strip()[:300]}")
    out = r.stdout.strip()
    if not out:
        return None
    data = json.loads(out)
    if paginate:  # --slurp: one array of pages, each a list
        return [x for page in data for x in page]
    return data


def ts(s):
    return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))


_qual = {}  # (login, strict) -> (ok, reason)
_hist = {}  # login -> merge_history(login)
_trusted = None


def trusted():
    """Lower-case logins listed in .github/trusted-reviewers (read from main's checkout; '#' starts a comment). An
    unreadable or missing file means nobody is listed."""
    global _trusted
    if _trusted is None:
        try:
            with open(TRUSTED_PATH, encoding="utf-8") as f:
                lines = f.read().splitlines()
        except OSError:
            lines = []
        _trusted = {x for x in (line.split("#", 1)[0].strip().lstrip("@").lower() for line in lines) if x}
    return _trusted


_searches = []       # when this pass made its last searches (monotonic)
SEARCH_PER_MINUTE = max(1, int(os.environ.get("SEARCH_PER_MINUTE", "25")))
SEARCH_UNTIL = None  # time.monotonic() no wait for a search may pass (the pass's own time limit); None: no limit


class SearchBudget(RuntimeError):
    """No time left to wait for another search."""


def search(query, read=None):
    """A search, paced under GitHub's 30 a minute: a run of voters not seen before used to end the pass as throttled.
    A wait that would pass SEARCH_UNTIL raises instead: that voter is unsure, and the item waits for the next pass."""
    now = time.monotonic()
    _searches[:] = [t for t in _searches if t > now - 60]
    wait = _searches[-SEARCH_PER_MINUTE] + 60 - now if len(_searches) >= SEARCH_PER_MINUTE else 0
    if SEARCH_UNTIL is not None and now + wait >= SEARCH_UNTIL:
        raise SearchBudget("no time left in this pass to wait for a search")
    if wait:
        print(f"{SEARCH_PER_MINUTE} searches in the last minute: waiting {wait:.0f} s")
        time.sleep(wait)
        now = time.monotonic()
    _searches.append(now)
    return (read or api)("search/issues?" + query)


def contribution_search(query, *, count_only=False):
    result = search(query) or {}
    count = result.get("total_count")
    if type(count) is not int or count < len(result.get("items") or []):
        raise RuntimeError("missing or invalid contribution count")
    # One match proves a contribution. A partial search cannot establish zero or a full history.
    if result.get("incomplete_results") and not (count_only and count > 0):
        raise RuntimeError("incomplete contribution search")
    return result


def merge_history(login):
    """(days, first): the distinct UTC days on which a pull request of `login` was merged here, and the first merge
    time (None when there is none). One search page of the 100 oldest is enough for nearly everyone; the 100 newest are
    read too only when there are more and the oldest fall on too few days (a batch of merges in one day). Cached per run."""
    if login in _hist:
        return _hist[login]
    q = urllib.parse.quote(f"repo:{REPO} is:pr is:merged author:{login}")
    days, first = set(), None
    for order in ("asc", "desc"):
        r = contribution_search(f"q={q}&per_page=100&sort=created&order={order}")
        items = r.get("items") or []
        for it in items:
            m = (it.get("pull_request") or {}).get("merged_at") or it.get("closed_at")
            if m:
                t = ts(m)
                days.add(t.date())
                first = t if first is None or t < first else first
        if first is None and r["total_count"]:
            # A later objection reuses this cache. Never turn undated matches into zero merges.
            raise RuntimeError("missing merge dates in contribution search")
        if r["total_count"] <= len(items) or len(days) >= MIN_MERGED_DAYS:
            break
    _hist[login] = (days, first)
    return days, first


def has_merged(login):
    """Whether `login` has at least one pull request merged here (one small search, or the merge history if read)."""
    if login in _hist:
        return _hist[login][1] is not None
    q = urllib.parse.quote(f"repo:{REPO} is:pr is:merged author:{login}")
    return contribution_search(f"q={q}&per_page=1", count_only=True)["total_count"] > 0


def qualifies(login, strict=True):
    """(ok, reason) for a voter; cached per run. strict: the rule for an approval or a confirmation; strict=False: the
    lighter rule for an objection (one merged pull request is enough). The rules are in the module docstring."""
    key = (login, strict)
    if key in _qual:
        return _qual[key]
    res = (False, "unknown")
    try:
        try:
            u = api(f"users/{login}")
        except RuntimeError as e:
            # A missing account is definitive. A 404/422 from a later search says nothing about the voter.
            if re.search(r"\bHTTP 404\b", str(e)) and not THROTTLED.search(str(e)):
                _qual[key] = (False, "account not found")
                return _qual[key]
            raise
        if u.get("type") != "User":
            res = (False, "not a user account")
        elif login.lower() in trusted():
            res = (True, "trusted reviewer")
        elif (NOW - ts(u["created_at"])).days < MIN_ACCOUNT_DAYS:
            res = (False, f"account younger than {MIN_ACCOUNT_DAYS} days")
        else:
            perm = permission_error = None
            try:
                perm = api(f"repos/{REPO}/collaborators/{login}/permission").get("permission")
            except RuntimeError as e:
                # A single merged PR can establish an objection even if the permission service is down.
                if THROTTLED.search(str(e)):
                    raise
                objection_fallback = not strict and re.search(r"\bHTTP 5\d\d\b", str(e))
                if not objection_fallback and not re.search(r"\bHTTP 40[34]\b", str(e)):
                    raise
                permission_error = e
            if perm in ("admin", "maintain", "write"):
                res = (True, "maintainer")
            elif not strict:
                res = ((True, "contributor") if has_merged(login)
                       else (False, "no merged contribution in this repository yet"))
            else:
                days, first = merge_history(login)
                if first is None:
                    res = (False, "no merged contribution in this repository yet")
                elif len(days) < MIN_MERGED_DAYS:
                    res = (False, f"pull requests merged here on {len(days)} of the {MIN_MERGED_DAYS} different days needed")
                elif (NOW - first).days < MIN_FIRST_MERGE_DAYS:
                    res = (False, f"first merged pull request here less than {MIN_FIRST_MERGE_DAYS} days ago")
                else:
                    res = (True, "contributor")
            # A positive contribution history suffices. Missing permission information cannot rule out a maintainer.
            if permission_error and not res[0]:
                raise permission_error
    except RuntimeError as e:
        res = (False, f"lookup failed ({e})")
    if not unsure(res[1]):
        _qual[key] = res
    return res


def unsure(why):
    return "lookup failed" in why


def rule_text():
    """The voting rule in one sentence, for the tally comments (keep it in step with the module docstring)."""
    return (f"a GitHub account at least {MIN_ACCOUNT_DAYS} days old with pull requests merged here on at least "
            f"{MIN_MERGED_DAYS} different days, the first at least {MIN_FIRST_MERGE_DAYS} days ago, or a maintainer, "
            "or a reviewer listed in .github/trusted-reviewers (an objection counts already with one merged pull "
            "request here)")


class WriteBudget(Exception):
    """MAX_WRITES reached: stop the pass; the pull requests left are taken by the next one."""


_writes = {"n": 0, "last": 0.0}


def write(path, method, body):
    """A label or comment write, spaced by WRITE_GAP and capped at MAX_WRITES a pass (GitHub limits content creation,
    and the limit is shared with the review tallies and the merger)."""
    if _writes["n"] >= MAX_WRITES:
        raise WriteBudget()
    wait = _writes["last"] + WRITE_GAP - time.monotonic()
    if wait > 0:
        time.sleep(wait)
    _writes["n"] += 1
    try:
        return api(path, method, body)
    finally:
        _writes["last"] = time.monotonic()


def list_comments(pr):
    return api(f"repos/{REPO}/issues/{pr}/comments?per_page=100", paginate=True) or []


def tally_comment(pr, body, comments=None):
    if DRY:
        print(f"--- #{pr} comment ---\n{body}\n")
        return
    if comments is None:
        comments = list_comments(pr)
    mine = [c for c in comments if MARK in (c.get("body") or "") and c["user"]["login"] == "github-actions[bot]"]
    if mine:
        if mine[-1]["body"] != body:
            return write(f"repos/{REPO}/issues/comments/{mine[-1]['id']}", "PATCH", {"body": body})
    else:
        return write(f"repos/{REPO}/issues/{pr}/comments", "POST", {"body": body})


def read_pr(num, stop=None):
    """Speculative reads share a stop signal. A throttled worker stops the others before their next request."""
    def get(path, paginate=False):
        if stop is not None and stop.is_set():
            raise RuntimeError("API rate limit on an earlier read")
        try:
            return api(path, paginate=paginate)
        except RuntimeError as e:
            if stop is not None and THROTTLED.search(str(e)):
                stop.set()
            raise

    pr = get(f"repos/{REPO}/pulls/{num}")
    if pr["state"] != "open":
        return {"pr": pr}
    return {"pr": pr,
            "files": get(f"repos/{REPO}/pulls/{num}/files?per_page=10") or [],
            "reviews": get(f"repos/{REPO}/pulls/{num}/reviews?per_page=100", paginate=True) or [],
            # the pull request says how many comments it has: with none, there is no tally to look for
            "comments": get(f"repos/{REPO}/issues/{num}/comments?per_page=100", paginate=True)
            if pr.get("comments", 1) and not DRY else []}


def process(num, kind="proposal", data=None, info=None):
    """kind: 'proposal' (content/proposals/<id>.json) or 'writeup' (content/papers/<slug>.md), both with the same vote.
    data: what read_pr() returned earlier (None: read now). info: filled with what the next pass needs to know."""
    info = {} if info is None else info
    data = data or read_pr(num)
    pr = data["pr"]
    if pr["state"] != "open":
        return
    author = pr["user"]["login"]
    head = pr["head"]["sha"]
    labels = {l["name"] for l in pr.get("labels", [])}
    label = LABEL if kind == "proposal" else "writeup"
    lines, blockers = [], []
    files = data["files"]
    fname = None
    folder, ext = ("content/proposals/", ".json") if kind == "proposal" else ("content/papers/", ".md")
    if kind == "writeup" and len(files) == 1 and files[0]["status"] == "added" and files[0]["filename"].startswith(folder) \
            and files[0]["filename"].count("/") == 2 and files[0]["filename"].endswith(ext):
        fname = files[0]["filename"].split("/")[-1]
        blob = api(f"repos/{REPO}/git/blobs/{files[0]['sha']}")
        if blob.get("size", 0) > 100000:
            blockers.append("the file is larger than 100 KB")
        else:
            try:
                text = base64.b64decode(blob["content"]).decode("utf-8")
                blockers += [f"format: {e}" for e in writeup_check.check(text, fname, author, writeup_check.confirmed_results())]
            except Exception as e:
                blockers.append(f"the file could not be read ({str(e)[:120]})")
    elif kind == "writeup":
        blockers.append("the pull request must add exactly one new file `content/papers/<slug>.md` and change nothing else")
    elif len(files) != 1 or files[0]["status"] != "added" or not files[0]["filename"].startswith("content/proposals/") \
            or files[0]["filename"].count("/") != 2 or not files[0]["filename"].endswith(".json"):
        blockers.append("the pull request must add exactly one new file `content/proposals/<id>.json` and change nothing else")
    elif files[0].get("changes", 0) > 400:
        blockers.append("the file is too long")
    else:
        fname = files[0]["filename"].split("/")[-1]
        blob = api(f"repos/{REPO}/git/blobs/{files[0]['sha']}")
        if blob.get("size", 0) > 20000:
            blockers.append("the file is larger than 20 KB")
        else:
            try:
                obj = json.loads(base64.b64decode(blob["content"]).decode("utf-8"))
                errs = proposal_check.check(obj, fname, author, proposal_check.known_catalogue(skip_file=fname))
                blockers += [f"format: {e}" for e in errs]
            except Exception as e:
                blockers.append(f"the file is not valid JSON ({str(e)[:120]})")

    latest = {}
    for r in data["reviews"]:
        if r["state"] in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED") and r.get("user"):
            latest[r["user"]["login"]] = r
    approvals, objections, ignored = [], [], []
    for login, r in sorted(latest.items()):
        if login.lower() == author.lower() or r["state"] == "DISMISSED":
            continue
        if r["state"] == "APPROVED" and r.get("commit_id") != head:
            ignored.append(f"@{login} (approved an earlier version; approve the current one again)")
            continue
        # an objection needs only the lighter rule: a stricter rule must not let a contested item through
        ok, why = qualifies(login, strict=r["state"] != "CHANGES_REQUESTED")
        if unsure(why):  # Do not drop a possible objection or keep querying a throttled API.
            raise RuntimeError(f"@{login} ({why})")
        if not ok:
            ignored.append(f"@{login} ({why})")
            continue
        if r["state"] == "CHANGES_REQUESTED":
            objections.append(f"@{login}")
        else:
            approvals.append(f"@{login}")

    hours = (NOW - ts(pr["created_at"])).total_seconds() / 3600
    if len(approvals) < APPROVALS:
        blockers.append(f"{len(approvals)} of {APPROVALS} approvals")
    if objections:
        blockers.append("changes requested by " + ", ".join(objections) + " (answer them, then they can approve)")
    if hours < MIN_OPEN_HOURS:
        # a fixed date, not "open for N h": the tally text then changes only when votes do (no PATCH every pass)
        opens = ts(pr["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS)
        blockers.append(f"the {MIN_OPEN_HOURS} h minimum (time for objections) ends {opens:%d %b %H:%M} UTC")
    if pr.get("draft"):
        blockers.append("draft pull request")
    if HOLD in labels:
        blockers.append("on hold by a maintainer")

    # b: something other than votes and time holds it (format, draft, hold), so it is not "ready"
    info.update(a=len(approvals), o=bool(objections), b=any(
        not x.startswith((f"{len(approvals)} of ", "changes requested", f"the {MIN_OPEN_HOURS} h")) for x in blockers))
    comments = data["comments"]

    lines.append(MARK)
    lines.append("**Community vote on this " + ("problem proposal" if kind == "proposal" else "write-up") + "**\n")
    lines.append(f"- Approvals on the current version: {len(approvals)}/{APPROVALS}" + (f" ({', '.join(approvals)})" if approvals else ""))
    if objections:
        lines.append("- Changes requested: " + ", ".join(objections))
    if ignored:
        lines.append("- Not counted: " + "; ".join(ignored))
    lines.append("")
    lines.append(f"Who can vote: {rule_text()}, other than the author. Approve with GitHub's \"Review changes → Approve\" after checking that "
                 + ("the problem is genuinely open (see the references), stated precisely, and not already listed on lefttosolve.com. "
                    if kind == "proposal" else
                    "the text states the result correctly, explains the Lean proof faithfully (every claim matches a lemma), credits "
                    "the solver and prior work, and is honestly labelled (status: ai-draft until a mathematician has checked it). ")
                 + "Request changes to object.")
    lines.append("")
    if blockers:
        lines.append("Not merged yet:\n" + "\n".join(f"- {b}" for b in blockers))
        try:
            wrote = tally_comment(num, "\n".join(lines), comments)
            if wrote:
                info["s"] = wrote.get("updated_at")
            elif label not in labels and not DRY:  # one write a visit: the label comes with a later read
                write(f"repos/{REPO}/issues/{num}/labels", "POST", {"labels": [label]})
        except WriteBudget:
            info["w"] = True  # tally still owed; the pass goes on reading, to find what can merge
        print(f"#{num}: waiting ({'; '.join(blockers)[:200]})")
        return
    lines.append("Approval threshold met. The pull request and votes will be checked again before merging.")
    try:
        tally_comment(num, "\n".join(lines), comments)
    except WriteBudget:
        pass  # the merge itself is not held back by the comment budget
    if DRY:
        print(f"#{num}: would merge")
        return
    # A tally write can wait for the write budget. Check mutable inputs after it. The blob is immutable,
    # and the merge itself is pinned to the head that passed validation.
    live = api(f"repos/{REPO}/pulls/{num}")
    if (live["state"] != "open" or live.get("draft") or live["head"]["sha"] != head
            or live.get("title") != pr.get("title") or live.get("base", {}).get("ref") != pr.get("base", {}).get("ref")
            or any(label["name"] == HOLD for label in live["labels"])
            or api(f"repos/{REPO}/pulls/{num}/reviews?per_page=100", paginate=True) != data["reviews"]):
        raise RuntimeError("pull request or votes changed, recheck next pass")
    try:
        merge(num, head, f"Add community problem {fname[:-5]} (#{num})" if kind == "proposal" else f"Add write-up {fname[:-3]} (#{num})")
    except RuntimeError as e:
        # A moving base is transient. A standing refusal (conflict, rule, permission) goes behind the others.
        if not re.search(r"base branch was modified|try the merge again", str(e), re.I):
            info["f"] = True
        raise
    print(f"#{num}: merged")
    return True


def merge(num, head, title):
    """Each attempt needs fresh votes and holds. Leave failures to the next pass."""
    result = api(f"repos/{REPO}/pulls/{num}/merge", "PUT",
                 {"merge_method": "squash", "sha": head, "commit_title": title})
    if not result or result.get("merged") is not True:
        raise RuntimeError("merge not confirmed")


def open_prs(phrase):
    """Every open pull request with the phrase in its title, all pages (one page of 50 silently left the rest out once
    more than 50 were open: 46 problem proposals on 30 Nov). A page that fails is retried, then the listing stops there
    with a message: the pull requests left are taken by the next pass."""
    q = urllib.parse.quote(f'repo:{REPO} is:pr is:open in:title "{phrase}"')
    out, seen = [], set()
    # search answers at most 1,000 hits: when the oldest 1,000 are full, the newest are read from the other end
    for order, page in ((o, n) for o in ("asc", "desc") for n in range(1, 11)):
        if order == "desc" and len(out) < 1000:
            break
        items = None
        for attempt in range(3):
            try:
                items = search(f"q={q}&per_page=100&page={page}&sort=created&order={order}")["items"]
                break
            except SearchBudget:
                break
            except Exception as e:
                if THROTTLED.search(str(e)):
                    raise
                print(f"search {phrase!r} page {page}: {e}")
                if attempt < 2:
                    time.sleep(20 * (attempt + 1))
        if items is None:
            print(f"search {phrase!r}: stopped at page {page}, the rest waits for the next pass")
            break
        overlap = order == "desc" and any(i["number"] in seen for i in items)
        out += [i for i in items if i["number"] not in seen]
        seen.update(i["number"] for i in items)
        if len(items) < 100 or overlap:
            break
    return out


def load_state():
    if not STATE_PATH:
        return {}
    try:
        with open(STATE_PATH, encoding="utf-8") as f:
            raw = json.load(f)
        return {k: v for k, v in raw.items() if isinstance(v, dict) and ts(v["t"]).tzinfo}
    except Exception:
        return {}


def save_state(state):
    if not STATE_PATH or DRY:
        return
    try:
        with open(STATE_PATH + ".tmp", "w", encoding="utf-8") as f:
            json.dump(state, f)
        os.replace(STATE_PATH + ".tmp", STATE_PATH)
    except OSError as e:  # losing a read cache must not prevent deployment of proposals already merged
        print(f"could not save proposal read state: {e}")


def is_ready(item, st):
    """The last read found enough approvals and no objection, and the minimum open time is over."""
    return bool(st) and st.get("a", 0) >= APPROVALS and not st.get("o") and not st.get("f") and not st.get("b") \
        and ts(item["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS) <= NOW


def moved(item, st):
    """Something happened since the last read, other than our own tally comment (s: its time)."""
    u = item.get("updated_at")
    return st.get("u") != u and not (st.get("u") and u and st.get("s") and u <= st["s"])


def unchanged(item, st):
    """No new read needed: not waiting to be merged, nothing happened since the last read, its minimum open time did
    not end since then, and that read is less than REVISIT_HOURS old (who qualifies changes with time)."""
    if not st or is_ready(item, st) or moved(item, st):
        return False
    last = ts(st["t"])
    if last < ts(item["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS) <= NOW:
        return False
    return (NOW - last).total_seconds() < REVISIT_HOURS * 3600


def order(todo, state):
    """The (item, kind) pairs to read, most useful first (see the module docstring)."""
    def key(pair):
        it = pair[0]
        st = state.get(str(it["number"]))
        if not st:
            tallied = it.get("comments") or it.get("labels")
            return (2, "" if tallied else "~")  # ties keep the listing's order, oldest first
        if st.get("f") and not moved(it, st):
            return (4, st["t"])
        if st.get("u") is None:  # the last read failed
            return (3, st["t"])
        if is_ready(it, st):
            return (0, st["t"])
        return (1 if moved(it, st) else 3, st["t"])

    def needed(item):
        st = state.get(str(item["number"]))
        return (st and st.get("w")) or not unchanged(item, st)

    return sorted((p for p in todo if needed(p[0])), key=key)


def main():
    global SEARCH_UNTIL
    start = time.monotonic()
    SEARCH_UNTIL = start + MAX_SECONDS if MAX_SECONDS else None
    merged = done = 0
    throttled = threading.Event()

    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))  # the outer limit: still run the finally below
    todo = []
    kinds = [("problem proposal", "problem proposal", "proposal"), ("write-up", "write-up:", "writeup")]
    try:
        for phrase, prefix, kind in kinds:
            todo += [(it, kind) for it in open_prs(phrase) if it["title"].lower().startswith(prefix)]
    except RuntimeError as e:
        if not THROTTLED.search(str(e)):
            raise
        print(f"GitHub throttled the listing: {e}")
        return
    state = load_state()
    listed = {str(it["number"]) for it, _ in todo}
    found = order(todo, state)
    print(f"{len(todo)} open, {len(todo) - len(found)} unchanged skipped, {len(found)} to read")
    # a page that failed to list keeps its state: drop entries only when they are older than any skip
    state = {k: v for k, v in state.items() if k in listed or (NOW - ts(v["t"])).total_seconds() < 86400}
    reader = ReadAhead(lambda n: read_pr(n, throttled), [it["number"] for it, _ in found], READ_AHEAD)
    try:
        for it, kind in found:
            if throttled.is_set():
                print("GitHub throttled a background read: the rest waits for the next pass")
                break
            if MAX_SECONDS and time.monotonic() - start > MAX_SECONDS:
                print(f"time budget of {MAX_SECONDS:.0f} s reached: the rest waits for the next pass")
                break
            num, info, failed = it["number"], {}, False
            old = state.get(str(num)) or {}
            # A recent, unchanged tally still owed can wait until we can write it. Read new votes and ready PRs.
            if _writes["n"] >= MAX_WRITES and old.get("w") and unchanged(it, old):
                continue
            try:
                data = reader.get(num)
                if throttled.is_set() or (MAX_SECONDS and time.monotonic() - start > MAX_SECONDS):
                    print("Throttled or out of time after reading, stopping the pass")
                    break
                merged += bool(process(num, kind, data, info))
            except WriteBudget:
                print(f"write budget of {MAX_WRITES} reached: the rest waits for the next pass")
                break
            except Exception as e:  # one bad pull request must not stop the others
                print(f"#{num}: error {e}")
                if THROTTLED.search(str(e)):
                    throttled.set()
                    print("GitHub is throttling this repository: the rest waits for the next pass")
                    break
                failed = True
            done += 1
            if failed and "f" not in info:
                # not counted as read; it still goes behind the never-read ones, so it cannot hold the queue
                info["u"] = None
            else:
                info["u"] = it.get("updated_at")
            state[str(num)] = {**info, "t": NOW.strftime("%Y-%m-%dT%H:%M:%SZ")}
            if failed and is_ready(it, old) and not old.get("e"):  # one more try at the front
                state[str(num)] = {**old, "e": 1}
            if done % SAVE_EVERY == 0:
                save_state(state)
    finally:
        reader.close()
        save_state(state)
        # After a rate limit leave earlier merges to the scheduled deploy of main.
        if merged and not DRY and not throttled.is_set():
            # Merges made with GITHUB_TOKEN do not trigger push workflows: start the deploy explicitly.
            try:
                api(f"repos/{REPO}/actions/workflows/deploy-cloudflare.yml/dispatches", "POST", {"ref": "main"})
            except RuntimeError as e:
                print(f"deploy dispatch failed: {e}")
    print(f"{done} read, {merged} merged, {_writes['n']} writes, {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
