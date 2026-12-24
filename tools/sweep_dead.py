#!/usr/bin/env python3
"""Close open pull requests whose file is already on main and which cannot be merged any more.

Each pull request still open is re-checked for mergeability by GitHub on every push to main, so the duplicates that
lost the race (another submission of the same target was merged first) slow every merge until the merger reaches them
in its queue. This sweeper closes them ahead of the queue, by the same rules as tools/backlog_pass.sh and
tools/verdict_one.sh:
  - exactly one changed file, proofs/<id>.lean, statements/<id>.lean or reductions/<id>.lean, added (not modified),
    and that path is on main; --ref must be main or an ancestor of it (checked against live main);
  - no commit of main that touched the file is this pull request's own (a merge GitHub has not registered yet,
    including a shorter replacement that modified the file), and its text is not the text on main;
  - the pull request is newer than (not the same as) the one that added the file (its "(#N)" on main): an older one lost no race, so it
    was skipped or held by the merger and is left for a person;
  - a proof is added, not modified (a modified proof may repair one broken by a corrected statement), has the same
    polarity as the file on main (OMA.solution or OMA.disproof: a disproof of a proved target may mean the statement
    is wrong), its statement is not flagged (content/open_review.json, content/community_review.json) and neither its
    statement nor its parent reduction changed on main after the proof there landed (a proof of the corrected
    statement from a stale fork shows as added), and tools/prooflen.py (from --ref) says `not_shorter` against the proof on main, read from the local checkout and
    again from live main: a proof that qualifies as a shorter replacement stays open for the merger;
  - a statement or reduction is closed when its path is on main (the merger rejects a second one; a modified one is
    rejected, not closed, and is left alone here);
  - pull requests on hold (tools/merger_hold.txt at --ref; the live comparison guards changes to it), drafts,
    "[infra] ..." titles, pull requests labelled needs-human-review (tools/backlog_pass.sh) or filed-early-reopened
    (reopened by the owner after a wrongful filed-early close, tools/reopen_filed_early.py) and pull requests
    by owners, members or collaborators are skipped;
  - right before closing, the pull request is read again and main must still agree with the snapshot on all
    relevant paths. A close is sent once because GitHub does not support an expected head on this endpoint.
    After a confirmed close, the tool checks for a concurrent change and verifies any necessary reopen.
Any doubt (an unreadable file, an unexpected answer, an error that retries do not clear) leaves the pull request open.

Main's file list comes from a local checkout (--base, no API call); the title (a bare target id) preselects the pull
requests whose file list is read (--thorough reads every one).

Reads through git (--source git; --source auto, the default, uses git whenever --base's origin answers ls-remote): the
GitHub API budget of this repository is exhausted most of the day (1 Dec), so the sweep stalled on its reads. Then
  - the open pull requests are the refs/pull/<n>/head refs of one ls-remote, less the numbers already landed on main
    ("(#n)" in main's history: the merger's, never closed here) and those --closed-cache knows closed at that head;
  - with --closed-cache, up to STATE_MAX GraphQL reads of STATE_BATCH states each skip closed heads before fetching;
  - every GraphQL read is GRAPHQL_GAP seconds after the last one and asks for rateLimit too: once fewer than
    POINTS_FLOOR points are left (or the answer does not say), the run sends no other one and stops. A pull request
    whose state or metadata was not read is not decided: the cursor stays before it and the next run reads it;
  - the head commit's subject ("proof: <id>", tools/oma.sh) stands for the title in the preselection; the heads
    preselected are fetched (commits and trees, --filter=blob:none) in chunks, and their file list is
    diff-tree --no-renames from the merge base with live main to the head, as GitHub lists it;
  - file texts (the head's, main's in --base and live main's) are read from git, their blobs fetched once per chunk;
  - live main is read with ls-remote before and after each close. The comparison with --ref uses local history or
    the compare API for the commits since the last complete comparison;
  - the metadata the rules read (open, base, draft, labels, title, author association) is read once per pull request
    the git rules would close, by GraphQL in batches of META_BATCH (REST for a pull request GraphQL did not answer, at
    most META_REST_MAX per run), and applied with the same rules; a pull request that is not open is left out and
    written to --closed-cache, so the next run does not read it again (a reopened one with the same head stays open).
The API also handles the close itself: the pull request read again, the close, its check and the comment, paced by
WRITE_GAP.

Default is a dry run: a TSV report (pr, head, path, decision) on stdout and counts on stderr; the closed rows of an
--apply report double as an undo list (reopen pull request pr if its head is still head, and check all closed? rows;
a reopen starts a new
check-proof run, whose pull_request trigger includes reopened). --apply closes (PATCH
state=closed, then the comment once the close is confirmed), at most --limit per run, WRITE_GAP seconds between
writes (GitHub's secondary limit on content-creating requests is about 80 per minute and 500 per hour, shared with
everything else using the token). --no-comment closes without the comment (one write per pull request instead of two).

--thorough reads the file list of every open pull request (one call each): mind the API budget.

Not checked: comments and reviews on the pull request (reading them costs an API call per candidate); a person who
wants one kept can reopen it, and the report lists every closed pull request with its head.

Load on GitHub: every closed proof pull request starts a (skipped) run of verdict.yml (pull_request_target: closed),
so prefer small --limit runs, --no-comment with a pinned notice, and quiet hours. Run it with a token of its own
(GH_TOKEN) so the sweep does not spend the merger's API budget.

Finding the pull request that added a file walks main's history. Successful history reads from the same pinned
commit are reused across candidates in one sweep. Build the changed-path index once in --base to make it fast: git commit-graph write --reachable --changed-paths

Exit status 1 when a run stopped early (listing failed, rate limited, hold list unreadable); 0 otherwise, including
a stop at --limit or a productive --run-seconds stop (soft wall-clock budget).

Usage: REPO=owner/name python3 -I tools/sweep_dead.py --base <checkout of main> [--ref HEAD] [--apply] [--limit 200]
       [--no-comment] [--max-pages N] [--newest-first] [--thorough] [--source auto|git|api] [--closed-cache FILE]
       [--cursor FILE] [--run-seconds S]
"""
import argparse
from functools import lru_cache
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import urllib.parse

REPO = os.environ.get("REPO", "lefttosolve2/open-math-agents")
WRITE_GAP = float(os.environ.get("WRITE_GAP", "1.0"))
GRAPHQL_GAP = float(os.environ.get("GRAPHQL_GAP", "3.0"))   # seconds between GraphQL reads: 600 take 30 minutes
RETRIES = 4
CHUNK = 400            # heads fetched per git fetch (tools/batch_check.sh fetches 400 at a time too)
META_BATCH = 50        # pull requests per GraphQL metadata read
STATE_BATCH = 100      # pull requests per GraphQL state read (open_only)
STATE_MAX = 600        # those reads per run: the repository's GITHUB_TOKEN has 1,000 GraphQL points an hour
POINTS_FLOOR = 400     # GraphQL points left to the repository's other jobs: under this the run stops
META_REST_MAX = 200    # REST reads per run for pull requests GraphQL did not answer
LIVE_TTL = 60.0        # seconds a live main read serves the file reads (at least; see live_ttl())
LIVE_TTL_MAX = 600.0
SAVE_SECONDS = 60.0    # cursor and closed cache are saved this often inside a chunk too
RUN_SECONDS = 0        # default --run-seconds (0: unlimited; RUN_SECONDS env overrides in scheduled workflows)
# Distinguishes permanent missing/force-pushed refs (safe to bisect in fetch_oids) from GitHub load/throttle errors
# (HTTP 429/502/503/504, gitmon, timeouts, transport EOF), where bisecting into 400 individual fetches amplifies load.
GIT_MISSING_REF_RE = re.compile(
    r"not our ref|couldn't find remote ref|no such ref|invalid refspec|unadvertised object|want [0-9a-f]{40} not valid",
    re.I,
)
GIT_THROTTLE_RE = re.compile(
    r"\b(?:429|502|503|504)\b|gitmon|rate.?limit|too many requests|heavy server load|timed out"
    r"|unable to access|failed to connect|the remote end hung up|early eof|rpc failed",
    re.I,
)
PATH_RE = re.compile(r"(proofs|reductions|statements)/[A-Za-z0-9_.'\-]+\.lean")
ID_RE = re.compile(r"[A-Za-z0-9_.'\-]+")
HOLD_LABELS = {"needs-human-review", "filed-early-reopened"}   # the second: reopened by the owner (12 Dec)
REVIEW_FILES = ("content/open_review.json", "content/community_review.json")
HOLD_FILE = "tools/merger_hold.txt"
PROOFLEN_FILE = "tools/prooflen.py"
SHARED_FILES = {*REVIEW_FILES, HOLD_FILE, PROOFLEN_FILE}   # what every decision rests on, besides its own paths
SHARED_MOVED = "stopped: review or hold files changed on main"
POINTS_STOP = "stopped: few GraphQL points left"
RESTARTS = 5           # times one run starts again at the new main after that
COMMENT = ("Closing: `{path}` is already on main (another {what} of the same target was merged first). "
           "Thank you; take the next problem. A shorter proof can still replace it: open a new pull request with it.")


class Doubt(Exception):
    """An answer that could not be trusted: the pull request stays open."""


class RateLimited(Exception):
    """A rate limit (429, or 403 "rate limit") on any call, or a write refused with 403: the run stops at once
    instead of carrying on without its comments or answering every later pull request with a doubt."""


class PointsLow(Exception):
    """Too few GraphQL points left, or an answer that does not say how many: the run stops, what it did not read stays
    undecided."""


class BudgetExpired(Exception):
    """Stop between reads. Never interrupt reconciliation of a write."""


class FetchFailed(Exception):
    """A batch failed for a reason other than a missing object."""


STOP = {}


def time_left():
    return GIT["deadline"] - time.monotonic() if "deadline" in GIT else float("inf")


def check_budget(timeout=None):
    """Check before a new read and cap its timeout at the remaining soft budget."""
    left = time_left()
    if left <= 0:
        raise BudgetExpired
    if timeout is None:
        return left if "deadline" in GIT else None
    return min(timeout, left)


def _run(cmd, inp):
    # errors="replace": a submitted file with invalid UTF-8 must not stop the run (prooflen.py reads the same way)
    try:
        r = subprocess.run(cmd, input=inp, capture_output=True, text=True, encoding="utf-8", errors="replace",
                           timeout=check_budget(45))
    except subprocess.TimeoutExpired:
        check_budget()
        return 1, "", "GitHub request timed out"
    return r.returncode, r.stdout, r.stderr


def gh(path, method="GET", fields=None, raw=False, expect=None, retry=True):
    """Retry read transport errors, 5xx and malformed responses. Stop on rate limits."""
    accept = "application/vnd.github.raw+json" if raw else "application/vnd.github+json"
    cmd = ["gh", "api", "-X", method, path, "-H", f"Accept: {accept}"]
    inp = None
    if fields is not None:
        cmd += ["--input", "-"]
        inp = json.dumps(fields)
    err, status = "", None
    for attempt in range(RETRIES if retry else 1):
        if attempt:
            delay = 2 ** attempt
            if status == 429:
                delay += 15 * attempt
            if time_left() <= delay:
                break
            time.sleep(delay)
        rc, out, err = _run(cmd, inp)
        if rc != 0:
            m = re.search(r"HTTP (\d{3})", err)
            status = int(m.group(1)) if m else None
            if path == "graphql":   # gh exits 1 on any GraphQL error, with the partial answer on stdout and no "HTTP nnn"
                if status == 429 or "rate limit" in err.lower():
                    raise RateLimited(f"{method} {path}: {err.strip()[:200]}")
                try:
                    data = json.loads(out)
                    if isinstance(data["data"]["repository"], dict):
                        return data
                except (ValueError, KeyError, TypeError):
                    pass
            # GitHub sheds load on this repository with a 429 "could not be processed due to heavy server load. Please
            # try again" (1 Dec), not a rate limit: a read is retried after a longer pause; a write still stops the run.
            if (status == 429 and method == "GET" and "heavy server load" in err.lower()
                    and attempt + 1 < (RETRIES if retry else 1)):
                continue
            if status == 429 or (status == 403 and "rate limit" in err.lower()):
                raise RateLimited(f"{method} {path}: {err.strip()[:200]}")
            if status is not None and status < 500:
                raise Doubt(f"{method} {path}: {err.strip()[:200]}", status)
            continue
        if raw:
            return out
        try:
            data = json.loads(out)
        except ValueError:
            err, status = "truncated or empty JSON", None
            continue
        if expect is not None and not isinstance(data, expect):
            err, status = f"unexpected answer {str(data)[:80]}", None
            continue
        return data
    if status == 429:  # no budget left to retry a heavy-load read
        raise RateLimited(f"{method} {path}: {err.strip()[:200]}")
    raise Doubt(f"{method} {path}: {err.strip()[:200]}", status)


def points_left():
    """Stop when the last GraphQL answer left fewer than POINTS_FLOOR points, or did not say."""
    if GIT.get("points_low"):
        raise PointsLow(GIT["points_low"])


def graphql(fields):
    """The repository's fields by one GraphQL read, GRAPHQL_GAP seconds after the last one; None when the answer has
    none. Its answer is used even when it is the one that reaches the floor: only later reads are refused."""
    points_left()
    wait = GIT.get("graphql_at", float("-inf")) + GRAPHQL_GAP - time.monotonic()
    if wait > 0:
        if time_left() <= wait:
            raise BudgetExpired
        time.sleep(wait)
    owner, name = REPO.split("/", 1)
    query = ("query($owner: String!, $name: String!) { rateLimit { remaining resetAt cost } "
             "repository(owner: $owner, name: $name) { " + fields + " } }")
    try:
        data = gh("graphql", "POST", {"query": query, "variables": {"owner": owner, "name": name}}, expect=dict)
    finally:
        GIT["graphql_at"] = time.monotonic()
    data = data.get("data") if isinstance(data.get("data"), dict) else {}
    rate = data.get("rateLimit") if isinstance(data.get("rateLimit"), dict) else {}
    left, cost = rate.get("remaining"), rate.get("cost")
    GIT["points"] = GIT.get("points", 0) + (cost if type(cost) is int else 1)
    GIT["graphql_reads"] = GIT.get("graphql_reads", 0) + 1
    if type(left) is not int:
        GIT["points_low"] = "GraphQL did not say how many points are left"
    elif left < POINTS_FLOOR:
        GIT["points_low"] = f"{left} GraphQL points left (floor {POINTS_FLOOR}) until {tsv(rate.get('resetAt'))}"
    return data.get("repository")


def main_files(base, ref):
    out = subprocess.run(["git", "-C", base, "ls-tree", "-r", "--name-only", ref, "--", "proofs", "statements",
                          "reductions"], capture_output=True, text=True, encoding="utf-8", errors="replace", check=True).stdout
    return set(out.split("\n")) - {""}


def title_id(title):
    t = re.sub(r"^\s*(proof|statement|reduction)s?\s*:\s*", "", title or "", flags=re.I).strip()
    return t if ID_RE.fullmatch(t) else None


def prooflen(old_text, new_text):
    """'shorter|not_shorter NEW OLD' from tools/prooflen.py, run as the merger runs it."""
    if not PROOFLEN["source"]:
        raise Doubt("cannot read prooflen.py from the selected main snapshot")
    with tempfile.TemporaryDirectory() as d:
        old, new = os.path.join(d, "incumbent.lean"), os.path.join(d, "submitted.lean")
        script = os.path.join(d, "prooflen.py")
        with open(old, "w", encoding="utf-8") as f:
            f.write(old_text)
        with open(new, "w", encoding="utf-8") as f:
            f.write(new_text)
        with open(script, "w", encoding="utf-8") as f:
            f.write(PROOFLEN["source"])
        r = subprocess.run([sys.executable, "-I", script, old, new],
                           capture_output=True, text=True, encoding="utf-8", errors="replace")
    if r.returncode != 0:
        raise Doubt("prooflen failed")
    return r.stdout.strip()


LANDED_RE = re.compile(r"\(#(\d+)\)\s*$")
MERGE_RE = re.compile(r"^Merge pull request #(\d+) from ")
POLARITY_RE = re.compile(r"\btheorem\s+OMA\.(solution|disproof)\b")
STAFF = {"OWNER", "MEMBER", "COLLABORATOR"}


def landing_pr(subject):
    match = LANDED_RE.search(subject) or MERGE_RE.match(subject)
    return int(match.group(1)) if match else None


def added_on_main(base, ref, path):
    """The commit that added path on main, and its pull request number if known."""
    line = history_log(base, ref, path, "-1", "--diff-filter=A", "--format=%H%x09%s") or ""
    commit, _, subject = line.strip().partition("\t")
    return commit, landing_pr(subject.strip())


def landed_by(base, ref, path):
    """Number of the pull request whose commit last added path on main, or None."""
    return added_on_main(base, ref, path)[1]


FLAGGED = set()
PROOFLEN = {"source": None}


# Every fetch here (and every on-demand fetch of a partial clone) adds a pack: no automatic gc, which would repack
# the whole checkout in the middle of a run.
NO_GC = ("-c", "gc.auto=0", "-c", "maintenance.auto=false")


def no_lazy_env():
    """The environment of a git read that must never fetch a missing object on demand (git 2.44 and later honour
    GIT_NO_LAZY_FETCH; older git ignores it, so the reads that name a head also check have_commit() first)."""
    return {**os.environ, "GIT_NO_LAZY_FETCH": "1"}


def git_out(base, *args, lazy=True):
    try:
        r = subprocess.run(["git", *NO_GC, "-C", base, *args], capture_output=True, text=True, encoding="utf-8",
                           errors="replace", env=None if lazy else no_lazy_env(),
                           timeout=check_budget())
    except subprocess.TimeoutExpired as e:
        raise BudgetExpired from e
    return r.stdout if r.returncode == 0 else None


@lru_cache(maxsize=4096)
def _cached_history_read(base, args):
    out = git_out(base, *args)
    if out is None:
        # Exceptions are never cached. A later candidate can still read this history.
        raise Doubt("could not read Git history")
    return out


def history_log(base, ref, path, *options, since=None):
    """Reuse history reads only when both ends of the walk name immutable commits."""
    revision = f"{since}..{ref}" if since else ref
    args = ("log", "--first-parent", *options, revision, "--", path)
    if not re.fullmatch(r"[0-9a-f]{40}", ref) or (since and not re.fullmatch(r"[0-9a-f]{40}", since)):
        return git_out(base, *args)
    try:
        return _cached_history_read(base, args)
    except Doubt:
        return None


def touched_by_self(base, ref, path, n):
    """Any first-parent commit of main that touched path is pull request n's own ("... (#n)")."""
    out = history_log(base, ref, path, "--format=%s")
    if out is None:
        raise Doubt(f"cannot read the history of {path}")
    return any(landing_pr(line.strip()) == n for line in out.splitlines())


def changed_after(base, ref, path, parent):
    """True when parent changed after the commit that added path, or None if unknown."""
    added, _ = added_on_main(base, ref, path)
    if not added:
        return None
    later = history_log(base, ref, parent, "-1", "--format=%H", since=added)
    return None if later is None else bool(later.strip())


def parents_of(pid):
    out = [f"statements/{pid}.lean"]
    while m := re.fullmatch(r"(.+)\.(R[0-9]{1,2})\.H[1-4]", pid):
        pid, reduction = m.groups()
        out.extend((f"reductions/{pid}.{reduction}.lean", f"statements/{pid}.lean"))
    return out


def flagged_ids(base, ref):
    ids = set()
    for src in REVIEW_FILES:
        try:
            f = json.loads(git_out(base, "show", f"{ref}:{src}") or "").get("flagged", {})
        except (ValueError, AttributeError) as e:
            raise Doubt(f"cannot read {src} at the selected main snapshot") from e
        if not isinstance(f, dict):
            raise Doubt(f"invalid flagged map in {src} at the selected main snapshot")
        ids.update(f)
    return ids


HELD = set()


def held_prs(base, ref):
    """Numbers in tools/merger_hold.txt on main (one per line, # comments): the merger leaves them alone."""
    text = git_out(base, "show", f"{ref}:{HOLD_FILE}")
    if text is None:
        raise Doubt(f"cannot read {HOLD_FILE} at the selected main snapshot")
    return parse_hold(text)


def parse_hold(text):
    return {int(x) for x in (re.sub(r"[^0-9]", "", line.split("#")[0]) for line in text.splitlines()) if x}


_shallow = {}


def is_shallow(base):
    """A shallow clone treats its boundary commit as a root, so it seems to add every file: landed_by would be wrong."""
    if base not in _shallow:
        r = subprocess.run(["git", "-C", base, "rev-parse", "--is-shallow-repository"], capture_output=True, text=True, encoding="utf-8", errors="replace")
        _shallow[base] = r.returncode != 0 or r.stdout.strip() != "false"
    return _shallow[base]


def polarity(text):
    found = set(POLARITY_RE.findall(text))
    return found.pop() if len(found) == 1 else None


def contents(path, ref):
    if GIT.get("on"):
        rev = live_main(max_age=live_ttl()) if ref == "main" else ref
        text = git_blob(rev, path, live=ref == "main")
        if text is None:
            raise Doubt(f"cannot read {path} at {rev[:12]} from git")
        return text
    return gh(f"repos/{REPO}/contents/{urllib.parse.quote(path)}?ref={ref}", raw=True)


def pr_files(n, sha):
    """The pull request's changed files as GitHub's files endpoint lists them ({"filename", "status"})."""
    if GIT.get("on"):
        if not have_commit(GIT["base"], sha):   # its fetch failed: never read it by name (see have_commit)
            raise Doubt(f"head {sha[:12]} not fetched")
        files = git_files(sha)
        if files is None:
            raise Doubt(f"cannot read the files of {sha[:12]} from git")
        return files
    return gh(f"repos/{REPO}/pulls/{n}/files?per_page=100", expect=list)


# ---- reads through git (--source git) --------------------------------------------------------------------------------
# GIT holds the run's git state: on (the reads above use git), base (the checkout), live (live main's commit, local,
# read at most LIVE_TTL seconds ago), files (head -> its file list) and blobs ((head, path) -> blob id, from diff-tree).
GIT = {}
STATUS = {"A": "added", "M": "modified", "D": "removed", "T": "changed"}


def git_run_result(base, *args, inp=None, timeout=300, lazy=True):
    """git in base, returning (stdout_bytes_or_None, stderr_text). lazy=False: no on-demand fetch (no_lazy_env)."""
    timeout = check_budget(timeout)
    try:
        r = subprocess.run(["git", *NO_GC, "-C", base, *args], input=inp, capture_output=True, timeout=timeout,
                           env=None if lazy else no_lazy_env())
    except subprocess.TimeoutExpired:
        check_budget()
        return None, "git command timed out"
    except OSError as e:
        return None, str(e)
    if r.returncode == 0:
        return r.stdout, ""
    return None, (r.stderr or b"").decode("utf-8", "replace")


def git_run(base, *args, inp=None, timeout=300, lazy=True):
    """git in base, bytes in and out; None on a failure or a timeout. lazy=False: no on-demand fetch (no_lazy_env)."""
    return git_run_result(base, *args, inp=inp, timeout=timeout, lazy=lazy)[0]


def git_retry(base, *args, inp=None, timeout=300, tries=3):
    for attempt in range(tries):
        if attempt:
            if time_left() <= 2 ** attempt:
                return None
            time.sleep(2 ** attempt)
        out = git_run(base, *args, inp=inp, timeout=timeout)
        if out is not None:
            return out
    return None


def partial_clone(base):
    return (git_out(base, "config", "--get", "remote.origin.promisor") or "").strip() == "true"


def have_commit(base, sha):
    """Whether base has the commit, never by asking for it: a partial clone fetches a missing object on demand, and
    for a commit that fetch (no negotiation) brings main's whole history again, 600 MB here (1 Dec). In a partial
    clone a commit counts as there only when a ref points to it: HEAD, refs/sweep/live-main or a fetched head."""
    known = GIT.setdefault("commits", set())
    if sha in known:
        return True
    if partial_clone(base):
        tips = git_out(base, "for-each-ref", "--format=%(objectname)", "refs/sweep/live-main", "refs/sweep/h/") or ""
        ok = sha in tips.split() or sha == (git_out(base, "rev-parse", "HEAD") or "").strip()
    else:
        ok = git_out(base, "cat-file", "-e", sha + "^{commit}") is not None
    if ok:
        known.add(sha)
    return ok


def fetch_live(base, live):
    """live main's commit in base (main fetched when it is not there yet)."""
    if have_commit(base, live):
        return True
    # bounded: main moves every few seconds, so this runs about once per LIVE_TTL, and a stalled fetch must not hang
    # the job (a failure is a doubt for the reader)
    start = time.monotonic()
    tips = ["--negotiation-tip=HEAD"]   # not the hundreds of fetched heads
    if git_out(base, "rev-parse", "-q", "--verify", "refs/sweep/live-main") is not None:
        tips.append("--negotiation-tip=refs/sweep/live-main")
    fetched = git_retry(base, "fetch", "-q", "--no-tags", *tips, "origin", "+refs/heads/main:refs/sweep/live-main",
                        timeout=300, tries=2)
    done = time.monotonic()
    GIT["fetch_seconds"] = done - start
    if fetched is None and GIT.get("sweep"):   # not this pull request's doubt: stop, or the cursor passes every later one unjudged
        raise FetchFailed("failed", "live main could not be fetched")
    # main may have moved on between the ls-remote and the fetch: an ancestor of the fetched tip is there too
    if not have_commit(base, live):
        if git_out(base, "merge-base", "--is-ancestor", live, "refs/sweep/live-main", lazy=False) is None:
            return False
        GIT["commits"].add(live)
    if (GIT.get("live") or (None,))[0] == live:
        GIT["live"] = (live, done)   # its age counts from when it can be used (file reads only)
    return True


def live_ttl():
    """How long the file reads may use one read of live main. Under throttling a fetch of main takes longer than
    LIVE_TTL, and with a fixed one every pull request judged fetched main again: at most a fifth of the time goes to
    those fetches. A close never relies on it (main_still_agrees)."""
    return max(LIVE_TTL, min(LIVE_TTL_MAX, 4 * GIT.get("fetch_seconds", 0.0))) if LIVE_TTL else 0


def live_main_git(base):
    out = git_retry(base, "ls-remote", "--refs", "--heads", "origin", "refs/heads/main", timeout=60)
    lines = out.decode("ascii", "replace").splitlines() if out is not None else []
    m = re.fullmatch(r"([a-f0-9]{40})\trefs/heads/main", lines[0]) if len(lines) == 1 else None
    return m.group(1) if m else None


def remote_heads(base):
    """{pull request: head} from one ls-remote of refs/pull/*/head, or None when origin does not answer."""
    out = git_retry(base, "ls-remote", "--refs", "origin", "refs/pull/*/head", timeout=300)
    if out is None:
        return None
    heads = {}
    for line in out.decode("ascii", "replace").splitlines():
        m = re.fullmatch(r"([a-f0-9]{40})\trefs/pull/([1-9][0-9]*)/head", line)
        if m:
            heads[int(m.group(2))] = m.group(1)
    return heads


def merged_numbers(base, ref):
    """Pull requests with a commit of their own on main ("... (#n)", first parent): the merger's, never closed here
    (judge() keeps every one whose commit touched its file; GitHub lists the others as merged or closed)."""
    out = git_out(base, "log", "--first-parent", "--format=%s", ref)
    if out is None:
        raise Doubt("cannot read main's history")
    return {n for n in (landing_pr(s.strip()) for s in out.splitlines()) if n}


def head_subjects(base, heads):
    """{head: subject of the head commit}: commits only (depth 1, no trees), in a new scratch repository beside --base
    for each call, so --base never becomes shallow. The filtered fetch makes the scratch a promisor repository, which
    would fetch a head the fetch missed on demand (all of main's history, with no negotiation): only the objects it
    holds are read (cat-file --batch-all-objects), never one by name. A head that could not be fetched is missing from
    the answer; the others are still there."""
    url = (git_out(base, "remote", "get-url", "origin") or "").strip()
    parent = GIT.get("scratch")
    if not url or not parent:
        return {}
    with tempfile.TemporaryDirectory(prefix="subjects-", dir=parent) as scratch:
        if git_run(scratch, "init", "-q", "--bare") is None:
            return {}
        fetch_oids(scratch, ["--depth", "1", "--filter=tree:0"], url, heads)
        out = git_run(scratch, "cat-file", "--batch-all-objects", "--batch", "--unordered", timeout=120,
                      lazy=False) or b""
    wanted, found, i = set(heads), {}, 0
    while i < len(out):
        end = out.find(b"\n", i)
        if end < 0:
            break
        header = out[i:end].split()
        i = end + 1
        if len(header) != 3:
            continue   # "<oid> missing"
        size = int(header[2])
        body = out[i:i + size]
        i += size + 1
        if header[1] == b"commit" and header[0].decode() in wanted:
            msg = body.split(b"\n\n", 1)
            found[header[0].decode()] = msg[1].split(b"\n", 1)[0].decode("utf-8", "replace") if len(msg) == 2 else ""
    return found


def fetch_heads(base, heads):
    """Commits and trees of the heads (no blobs) into base, each under refs/sweep/h/<head> (what have_commit() reads);
    True when every one arrived."""
    # --filter only for a partial clone (git refuses it otherwise); a full clone fetches the blobs too
    fetch_oids(base, ["--filter=blob:none"] if partial_clone(base) else [], "origin", heads, "refs/sweep/h/")
    return all(have_commit(base, h) for h in heads)


def drop_head_refs(base):
    refs = git_out(base, "for-each-ref", "--format=delete %(refname)", "refs/sweep/h/")
    if refs:
        git_run(base, "update-ref", "--stdin", inp=refs.encode())


def fetch_oids(repo, opts, remote, oids, prefix=None):
    """Fetch objects by id (each under prefix<id> when prefix is given).

    Only split a batch when the server identifies a missing object. A transport or authentication
    failure affects the whole batch and splitting it would amplify load."""
    def fetch(part, tries):
        specs = "".join((f"+{o}:{prefix}{o}" if prefix else o) + "\n" for o in part).encode()
        for attempt in range(tries):
            if attempt:
                delay = 2 ** attempt
                if time_left() <= delay:
                    break
                time.sleep(delay)
            out, err = git_run_result(repo, "fetch", "-q", "--no-tags", "--no-write-fetch-head", *opts, "--stdin",
                                      remote, inp=specs, timeout=600)
            if out is not None:
                return True
            if GIT_MISSING_REF_RE.search(err) and not GIT_THROTTLE_RE.search(err):
                return False
        kind = "throttled" if GIT_THROTTLE_RE.search(err) else "failed"
        raise FetchFailed(kind, err.strip().splitlines()[-1][:200] if err.strip() else "git fetch failed")

    if not oids or fetch(oids, 3) or len(oids) == 1:
        return
    for i in range(0, len(oids), 50):
        part = oids[i:i + 50]
        if len(oids) <= 50 or (not fetch(part, 1) and len(part) > 1):
            for oid in part:
                fetch([oid], 1)


def git_files(sha):
    """diff-tree --no-renames from the merge base of live main and the head to the head: the list GitHub's files
    endpoint shows (a rename shows as a deletion and an addition, two files, which keep the pull request open as a
    renamed file does)."""
    if sha in GIT["files"]:
        return GIT["files"][sha]
    base = GIT["base"]
    if not have_commit(base, sha):   # never let merge-base ask a partial clone for the head (a full-history fetch)
        return None
    live = live_main(max_age=live_ttl())
    merge_base = (git_out(base, "merge-base", live, sha, lazy=False) or "").strip() if fetch_live(base, live) else ""
    out = (git_run(base, "diff-tree", "-r", "--no-renames", "--raw", "-z", merge_base, sha, lazy=False)
           if merge_base else None)
    if out is None:
        return None
    toks, files, i = out.split(b"\0"), [], 0
    while i + 1 < len(toks) and toks[i].startswith(b":"):
        meta, path = toks[i][1:].split(b" "), toks[i + 1].decode("utf-8", "replace")
        if len(meta) != 5:
            return None
        files.append({"filename": path, "status": STATUS.get(meta[4][:1].decode(), meta[4].decode())})
        GIT["blobs"][(sha, path)] = meta[3].decode()
        i += 2
    GIT["files"][sha] = files
    return files


def git_blob(rev, path, live=False):
    """The file's text at rev (a commit) or None; its blob is fetched on demand when prefetch_blobs() missed it. The
    commit itself must be there: live main (live=True) is fetched when it is not, any other commit (a head) never."""
    base = GIT["base"]
    if SHA_RE.fullmatch(rev) and not (fetch_live(base, rev) if live else have_commit(base, rev)):
        return None
    out = git_run(base, "cat-file", "blob", f"{rev}:{path}", timeout=120)
    return None if out is None else out.decode("utf-8", "replace")


def tree_blobs(base, rev, paths):
    """{path: blob id} at rev for those of paths that exist there (trees only, no blob is read)."""
    out = git_run(base, "ls-tree", "-z", rev, "--", *paths) if paths and have_commit(base, rev) else None
    found = {}
    for entry in (out or b"").split(b"\0"):
        meta, _, path = entry.partition(b"\t")
        meta = meta.split()
        if len(meta) == 3 and meta[1] == b"blob":
            found[path.decode("utf-8", "replace")] = meta[2].decode()
    return found


def prefetch_blobs(base, ref, pairs):
    """One fetch for the blobs the rules may read: each (head, path)'s text at the head, in --ref and on live main.
    Missing blobs can be read on demand. Stop on throttling before triggering more reads."""
    paths = sorted({p for _, p in pairs})
    want = {GIT["blobs"][k] for k in pairs if k in GIT["blobs"]}
    for rev in {ref, live_main(max_age=live_ttl())}:
        for i in range(0, len(paths), 500):
            want.update(tree_blobs(base, rev, paths[i:i + 500]).values())
    if want:   # never turn a throttled prefetch into hundreds of on-demand requests
        out, err = git_run_result(base, "fetch", "-q", "--no-tags", "--no-write-fetch-head", "--stdin", "origin",
                                  inp="".join(o + "\n" for o in sorted(want)).encode(), timeout=600)
        if out is None and GIT_THROTTLE_RE.search(err):
            raise FetchFailed("throttled", err.strip().splitlines()[-1][:200])


# ---- pull request metadata for the pull requests the git rules would close ------------------------------------------
META_FIELDS = ("number state isDraft baseRefName headRefOid title authorAssociation changedFiles author { login } "
               "labels(first: 50) { nodes { name } pageInfo { hasNextPage } }")


def rest_shape(node, n):
    """A GraphQL pull request in the shape of the REST fields the rules read, or None when anything is off."""
    if not isinstance(node, dict) or node.get("number") != n:
        return None
    labels = node.get("labels")
    state, base, head = node.get("state"), node.get("baseRefName"), node.get("headRefOid")
    if (state not in ("OPEN", "CLOSED", "MERGED") or not isinstance(node.get("isDraft"), bool)
            or not isinstance(base, str) or not isinstance(head, str) or not isinstance(node.get("title"), str)
            or not isinstance(node.get("authorAssociation"), str) or not isinstance(labels, dict)
            or not isinstance(labels.get("nodes"), list) or not isinstance(labels.get("pageInfo"), dict)):
        return None
    names = [lb.get("name") if isinstance(lb, dict) else None for lb in labels["nodes"]]
    author = node.get("author")
    return {"number": n, "state": "open" if state == "OPEN" else "closed", "merged": state == "MERGED",
            "draft": node["isDraft"], "base": {"ref": base}, "head": {"sha": head}, "title": node["title"],
            "author_association": node["authorAssociation"], "changed_files": node.get("changedFiles"),
            "user": {"login": author.get("login")} if isinstance(author, dict) else None,
            # more labels than one page: a label that is not there stands for the ones not read (protected_pr())
            "labels": [{"name": nm} for nm in names] if labels["pageInfo"].get("hasNextPage") is False
            and all(isinstance(nm, str) for nm in names) else None}


def pr_meta(numbers):
    """{n: pull request (REST shape) or None when unreadable}: GraphQL in batches, REST for what it did not answer."""
    found = {}
    for i in range(0, len(numbers), META_BATCH):
        part = numbers[i:i + META_BATCH]
        try:
            repo = graphql(" ".join(f"p{n}: pullRequest(number: {int(n)}) {{ {META_FIELDS} }}" for n in part))
        except Doubt:
            repo = None
        for n in part:
            pr = rest_shape(repo.get(f"p{n}") if isinstance(repo, dict) else None, n)
            if pr is None and GIT.get("rest", 0) < META_REST_MAX:
                GIT["rest"] = GIT.get("rest", 0) + 1
                try:
                    pr = gh(f"repos/{REPO}/pulls/{n}", expect=dict)
                except Doubt:
                    pr = None
            found[n] = pr
    return found


def read_cache(path):
    known = {}
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                m = re.fullmatch(r"([1-9][0-9]*)\t([a-f0-9]{40})", line.strip())
                if m:
                    known[int(m.group(1))] = m.group(2)
    except OSError:
        pass
    return known


def write_cache(path, known):
    tmp = path + ".tmp"
    try:
        with open(tmp, "w", encoding="utf-8") as f:
            f.writelines(f"{n}\t{h}\n" for n, h in sorted(known.items()))
        os.replace(tmp, path)
    except OSError as e:
        print(f"closed cache not written: {e}", file=sys.stderr)


def read_cursor(path):
    """Last decision and end of this pass. Accept the original single-number cursor too."""
    try:
        with open(path, encoding="utf-8") as f:
            match = re.fullmatch(r"([1-9][0-9]*)(?:\t([1-9][0-9]*))?", f.readline().strip())
            if match:
                return int(match[1]), int(match[2] or 0)
    except (OSError, ValueError):
        pass
    return 0, 0


def write_cursor(path, n, end):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(f"{n}\t{end}\n")
    os.replace(tmp, path)


def resume_order(rows, cursor, end, newest_first=False):
    """Finish the original pass before wrapping. New arrivals cannot keep moving its end."""
    if not cursor:
        return rows
    if newest_first:
        return [r for r in rows if r["number"] < cursor] + [r for r in rows if r["number"] >= cursor]
    tail = [r for r in rows if cursor < r["number"] <= end]
    return tail + [r for r in rows if r["number"] <= cursor or r["number"] > end]


# The same comparison from git when --base can reach the live main: one fetch of main, then local reads. GitHub's
# compare API answered truncated JSON for this repository under load (1 Dec), which stopped every sweep at its first
# check. The fields are those main() and main_still_agrees() read from the API's answer; None (then the API) when git
# cannot answer or anything does not add up.
COMPARE_BASE = {}
SHA_RE = re.compile(r"[a-f0-9]{40}")


def compare_git(ref, live):
    base = COMPARE_BASE.get("path")
    if not base or not SHA_RE.fullmatch(ref or "") or not SHA_RE.fullmatch(live or ""):
        return None
    try:
        if not have_commit(base, ref) or not fetch_live(base, live):
            return None
    except FetchFailed:
        return None
    merge_base = (git_out(base, "merge-base", ref, live) or "").strip()
    behind = (git_out(base, "rev-list", "--count", f"{live}..{ref}") or "").strip()
    ahead = (git_out(base, "rev-list", "--count", f"{ref}..{live}") or "").strip()
    if not SHA_RE.fullmatch(merge_base) or not behind.isdigit() or not ahead.isdigit():
        return None
    behind, ahead = int(behind), int(ahead)
    status = ("identical" if not (ahead or behind) else "ahead" if not behind
              else "behind" if not ahead else "diverged")
    log = git_out(base, "log", "--reverse", "--format=%B%x00", f"{ref}..{live}")
    diff = git_out(base, "diff", "--name-status", "--no-renames", "-z", merge_base, live)
    if log is None or diff is None:
        return None
    parts = log.split("\0")
    if parts and not parts[-1].strip():
        parts.pop()
    commits = [{"commit": {"message": part.strip("\n")}} for part in parts]
    if len(commits) != ahead:
        return None
    files, toks, i = [], diff.split("\0"), 0
    while i < len(toks) and toks[i]:
        st = toks[i]
        if st[:1] in ("R", "C"):
            if i + 2 >= len(toks):
                return None
            files.append({"filename": toks[i + 2], "previous_filename": toks[i + 1], "status": "renamed"})
            i += 3
        else:
            if i + 1 >= len(toks):
                return None
            files.append({"filename": toks[i + 1], "status": st})
            i += 2
    return {"status": status, "ahead_by": ahead, "behind_by": behind, "merge_base_commit": {"sha": merge_base},
            "commits": commits, "files": files, "complete": True}


def extend_delta(ref, live):
    """The last complete comparison plus GitHub's of the few commits since: one API read, not a fetch of main."""
    tip, old = GIT.get("delta", {}).get(ref, (ref, {"commits": [], "files": []}))
    try:
        new = gh(f"repos/{REPO}/compare/{tip}...{live}", expect=dict, retry=False)
    except Doubt:
        return None
    commits, files, mb = new.get("commits"), new.get("files"), new.get("merge_base_commit")
    if (new.get("status") != "ahead" or new.get("behind_by") != 0 or not isinstance(mb, dict) or mb.get("sha") != tip
            or not isinstance(commits, list) or not isinstance(files, list) or type(new.get("ahead_by")) is not int
            or not 0 < new["ahead_by"] == len(commits) <= 250 or len(files) >= 300):
        return None
    commits, files = old["commits"] + commits, old["files"] + files
    return {"status": "ahead", "ahead_by": len(commits), "behind_by": 0, "merge_base_commit": {"sha": ref},
            "commits": commits, "files": files, "complete": True}


def compare_main(ref, live):
    base = COMPARE_BASE.get("path")
    delta = extend_delta(ref, live) if GIT.get("on") and base and not have_commit(base, live) else None
    if delta is None:
        delta = compare_git(ref, live)
    if delta is None:
        return gh(f"repos/{REPO}/compare/{ref}...{live}", expect=dict)
    if delta["status"] == "ahead":
        GIT["delta"] = {ref: (live, delta)}
    return delta


_main_delta = {}


def live_main(max_age=0.0):
    """Live main's commit: ls-remote when --base's origin answers (the API otherwise). max_age > 0 accepts a read
    that recent (the file reads of the git source); main_still_agrees() always reads afresh."""
    cached = GIT.get("live")
    if max_age and cached and time.monotonic() - cached[1] <= max_age:
        return cached[0]
    base = COMPARE_BASE.get("path")
    live = live_main_git(base) if base and not GIT.get("no_ls_remote") else None
    if live is None:
        GIT["no_ls_remote"] = not GIT.get("on")   # an origin that did not answer is not asked again this run
        try:
            live = live_main_api()
        except Doubt:
            GIT["unread"] = "main could not be read"   # not this pull request's doubt: settle() stops
            raise
    GIT["live"] = (live, time.monotonic())
    return live


def live_main_api():
    obj = gh(f"repos/{REPO}/git/ref/heads/main", expect=dict).get("object")
    live = obj.get("sha") if isinstance(obj, dict) and obj.get("type") == "commit" else None
    if not isinstance(live, str) or not re.fullmatch(r"[a-f0-9]{40}", live):
        raise Doubt("unexpected GitHub response for the main ref")
    return live


def main_delta(ref, live):
    key = (ref, live)
    if key not in _main_delta:
        delta = compare_main(ref, live)
        _main_delta.clear()
        _main_delta[key] = delta
    return _main_delta[key]


def main_still_agrees(ref, n, path):
    """Check a complete comparison. GitHub's compare API caps the first page at 250 commits and 300 files, so a longer
    one from there is not trusted; git's (compare_git) has no cap. Main gains ~180 files an hour (22 Dec), more in
    busy hours: with the caps on git's answer too, a long run could close nothing more once --ref was that far behind."""
    live = live_main()
    if live == ref:
        return True
    delta = main_delta(ref, live)
    merge_base = delta.get("merge_base_commit")
    if not isinstance(merge_base, dict) or merge_base.get("sha") != ref or delta.get("behind_by") != 0:
        return False
    if delta.get("status") == "identical":
        return delta.get("ahead_by") == 0
    commits, files, ahead = delta.get("commits"), delta.get("files"), delta.get("ahead_by")
    if (delta.get("status") != "ahead" or not isinstance(commits, list) or not isinstance(files, list)
            or type(ahead) is not int or not 0 < ahead == len(commits)
            or delta.get("complete") is not True and (ahead > 250 or len(files) >= 300)):
        return False

    protected = {path, HOLD_FILE}
    if path.startswith("proofs/"):
        protected.update((*REVIEW_FILES, PROOFLEN_FILE, *parents_of(path[len("proofs/"):-len(".lean")])))
    for item in files:
        if (not isinstance(item, dict) or not isinstance(item.get("filename"), str)
                or item["filename"] in protected
                or item.get("previous_filename") in protected):
            if isinstance(item, dict) and SHARED_FILES & {item.get("filename"), item.get("previous_filename")}:
                GIT["shared_moved"] = True   # not about this pull request: no later one can be closed at this ref
            return False
    for item in commits:
        commit = item.get("commit") if isinstance(item, dict) else None
        msg = commit.get("message") if isinstance(commit, dict) else None
        if not isinstance(msg, str) or not msg.strip():
            return False
        if landing_pr(msg.splitlines()[0].strip()) == n:
            return False
    return True


def label_names(labels):
    """None means we cannot rule out a hold."""
    if not isinstance(labels, list):
        return None
    names = set()
    for label in labels:
        name = label.get("name") if isinstance(label, dict) else None
        if not isinstance(name, str) or not name.strip():
            return None
        names.add(name)
    return names


def meta_verdict(pr):
    """The rules on the pull request's metadata: (decision, path, reason) when one applies, else None."""
    title = pr.get("title") or ""
    if pr.get("draft"):
        return "skip", "", "draft"
    names = label_names(pr.get("labels"))
    if names is None:
        return "skip", "", "labels unreadable"
    held = HOLD_LABELS & names
    if held:
        return "skip", "", "label " + ",".join(sorted(held))
    if re.match(r"^\s*\[(infra|batch)\]", title, re.I):
        return "skip", "", "infrastructure proposal"
    if (pr.get("base") or {}).get("ref") != "main":
        return "skip", "", "not into main"
    if pr.get("author_association") in STAFF:
        return "skip", "", "maintainer's pull request"
    return None


def preselected(title, files_on_main):
    tid = title_id(title)
    return bool(tid and any(f"{d}/{tid}.lean" in files_on_main for d in ("proofs", "statements", "reductions")))


def judge(pr, files_on_main, base, ref, thorough):
    """(decision, path, reason) for one listed pull request; decision is dead, keep, skip or none (not preselected).
    A pull request listed from git ("meta": False) has no metadata yet: the caller applies meta_verdict() to it once
    read, before a dead one is closed."""
    n, title = pr["number"], pr.get("title") or ""
    if n in HELD:
        return "skip", "", "on hold (tools/merger_hold.txt)"
    if pr.get("meta") is not False:
        verdict = meta_verdict(pr)
        if verdict:
            return verdict
    if not thorough and not preselected(title, files_on_main):
        return "none", "", "title names no file on main"
    files = pr_files(n, pr["head"]["sha"])
    if len(files) != 1 or not isinstance(files[0], dict):
        return "keep", "", f"{len(files)} changed files"
    path, status = files[0].get("filename", ""), files[0].get("status")
    if not PATH_RE.fullmatch(path):
        return "keep", path, "unexpected path"
    if path not in files_on_main:
        return "keep", path, "path not on main"
    sha = pr["head"]["sha"]
    if not isinstance(sha, str) or not sha:
        return "keep", path, "unknown head"
    if is_shallow(base):
        return "keep", path, "needs full history (--base is a shallow clone)"
    landed = landed_by(base, ref, path)
    if landed is None:
        return "keep", path, "no pull request number on the commit that added the file"
    if n == landed:
        # this pull request's own commit is on main: GitHub has not marked it merged yet (its events lag at times);
        # closing it now would record a merged proof as closed
        return "keep", path, "landed by this pull request itself (not yet marked merged)"
    if n < landed:
        return "keep", path, f"filed before #{landed}, which added the file: left for a person"
    if touched_by_self(base, ref, path, n):
        return "keep", path, "a commit of this pull request is on main (not yet marked merged)"
    if path.startswith("proofs/"):
        if status != "added":
            return "keep", path, f"status {status}, left for the merger"
        pid = path[len("proofs/"):-len(".lean")]
        if pid in FLAGGED:
            return "keep", path, "statement flagged: left for the merger"
        for parent in parents_of(pid):
            if parent not in files_on_main:
                continue
            after = changed_after(base, ref, path, parent)
            if after is None or after:
                return "keep", path, f"{parent} changed after the proof on main landed (or unknown): left for a person"
        submitted = contents(path, sha)
        local = git_out(base, "show", f"{ref}:{path}")
        if not local or not local.strip() or not submitted.strip():
            return "keep", path, "empty or unreadable file"
        mine, theirs = polarity(submitted), polarity(local)
        if mine is None or theirs is None or mine != theirs:
            return "keep", path, "proof and disproof (or unknown polarity): the statement may need a look"
        res = prooflen(local, submitted)
        if not res.startswith("not_shorter "):
            return "keep", path, f"shorter replacement ({res})"
        # main moves: the decision is taken against the proof on main now, as the merger takes it
        live = contents(path, "main")
        if not live.strip():
            return "keep", path, "empty file on main"
        if live == submitted:
            return "keep", path, "identical to the file on main (its own merge, not yet registered?)"
        if polarity(live) != mine:
            return "keep", path, "proof and disproof on live main (or unknown polarity): the statement may need a look"
        res = prooflen(live, submitted)
        if not res.startswith("not_shorter "):
            return "keep", path, f"shorter replacement ({res})"
        return "dead", path, res
    if status != "added":
        return "keep", path, f"status {status}, left for the merger"
    submitted = contents(path, sha)
    live = contents(path, "main")
    if not submitted.strip() or not live.strip():
        return "keep", path, "empty or unreadable file"
    if live == submitted:
        return "keep", path, "identical to the file on main (its own merge, not yet registered?)"
    return "dead", path, "already on main"


_writes = {"last": 0.0}


def wait_write_slot():
    wait = _writes["last"] + WRITE_GAP - time.monotonic()
    if wait > 0:
        time.sleep(wait)


def write(path, method, fields):
    wait_write_slot()
    try:
        return gh(path, method, fields, expect=dict, retry=False)
    except Doubt as e:
        if len(e.args) > 1 and e.args[1] in (403, 429):
            raise RateLimited(e.args[0]) from e
        raise
    finally:
        _writes["last"] = time.monotonic()


def pr_head(pr):
    head = pr.get("head")
    return head.get("sha") if isinstance(head, dict) else None


def protected_pr(pr):
    base, names = pr.get("base"), label_names(pr.get("labels"))
    return (not isinstance(base, dict) or base.get("ref") != "main"
            or pr.get("draft") is not False or pr.get("changed_files") != 1
            or not isinstance(pr.get("author_association"), str) or pr["author_association"] in STAFF
            or not isinstance(pr.get("title"), str) or re.match(r"^\s*\[(infra|batch)\]", pr["title"], re.I)
            or names is None or bool(names & HOLD_LABELS))


def reopen(endpoint, head, reason):
    """Try once to undo a confirmed close and reconcile a lost reopen response."""
    try:
        res = write(endpoint, "PATCH", {"state": "open"})
    except RateLimited:
        STOP["why"] = "rate limited"
        return None, f"{reason}; reopen unconfirmed (rate limit): check this pull request", head
    except Doubt:
        res = {}
    if res.get("state") != "open":
        try:
            res = gh(endpoint, expect=dict)
        except RateLimited:
            STOP["why"] = "rate limited"
            return None, f"{reason}; reopen unconfirmed (rate limit): check this pull request", head
        except Doubt:
            return None, f"{reason}; reopen unconfirmed: check this pull request", head
    head = pr_head(res) or head
    if res.get("state") == "open":
        return False, f"{reason}; reopened", head
    if res.get("state") == "closed" and res.get("merged") is False:
        STOP["why"] = "reopen failed"
        return True, f"{reason}; still closed: reopen it", head
    return None, f"{reason}; reopen unconfirmed: check this pull request", head


def close(n, sha, path, comment, ref):
    """Return (closed, reason, observed head), with closed=None when the close is unconfirmed."""
    endpoint = f"repos/{REPO}/pulls/{n}"
    wait_write_slot()
    # A hold can land between closes. Recheck after the write gap, even if the previous close just read main.
    if not main_still_agrees(ref, n, path):
        return False, "main changed or comparison incomplete: refresh --base", sha
    cur = gh(endpoint, expect=dict)
    if cur.get("state") != "open":
        return False, "no longer open", pr_head(cur) or sha
    if pr_head(cur) != sha:
        return False, "head changed", pr_head(cur) or sha
    if protected_pr(cur):
        return False, "pull request is now protected or its metadata is incomplete", sha
    check_budget()
    # Once a write starts, finish verification and any necessary reopen even if the budget expires.
    deadline = GIT.pop("deadline", None)
    try:
        return close_and_verify(endpoint, n, sha, path, comment, ref)
    finally:
        if deadline:
            GIT["deadline"] = deadline


def close_and_verify(endpoint, n, sha, path, comment, ref):
    print(f"closing #{n} at {sha}", file=sys.stderr, flush=True)   # the log names it even if the job is cut here
    try:
        res = write(endpoint, "PATCH", {"state": "closed"})
    except RateLimited:
        STOP["why"] = "rate limited"
        return None, "close refused or unconfirmed (rate limit): check this pull request", sha
    except Doubt:
        res = {}
    confirmed_write = res.get("state") == "closed" and res.get("merged") is False
    head = pr_head(res) or sha
    try:
        cur = gh(endpoint, expect=dict)
    except RateLimited:
        STOP["why"] = "rate limited"
        return None, "close verification rate limited: check this pull request", head
    except Doubt:
        if confirmed_write:
            return reopen(endpoint, head, "could not verify the close")
        return None, "close sent; follow-up read unconfirmed: check this pull request", head
    head = pr_head(cur) or head
    if cur.get("state") == "open" and not confirmed_write:
        return None, "pull request still open after an unconfirmed close: check for a delayed update", head
    if cur.get("state") == "open" or cur.get("merged"):
        return False, "pull request is open or merged", head
    if cur.get("state") != "closed" or cur.get("merged") is not False:
        return None, "unexpected state after close: check this pull request", head
    try:
        agrees = main_still_agrees(ref, n, path)
    except RateLimited:
        STOP["why"] = "rate limited"
        return None, "main verification rate limited: check this pull request", head
    except Doubt:
        agrees = False
    if pr_head(cur) != sha or pr_head(res) not in (None, sha) or protected_pr(cur) or not agrees:
        reason = "pull request or main changed while closing, or could not be verified"
        if confirmed_write:
            return reopen(endpoint, head, reason)
        return None, f"{reason}; close response unconfirmed: check this pull request", head
    if comment and confirmed_write:
        what = "proof" if path.startswith("proofs/") else "submission"
        try:
            write(f"repos/{REPO}/issues/{n}/comments", "POST", {"body": COMMENT.format(path=path, what=what)})
        except RateLimited:
            STOP["why"] = "rate limited"
            return True, "closed; comment refused (rate limit)", head
        except Doubt:
            return True, "closed; comment failed", head
    return True, "closed", head


def list_open(max_pages, newest_first):
    page = 1
    while not max_pages or page <= max_pages:
        direction = "desc" if newest_first else "asc"
        prs = gh(f"repos/{REPO}/pulls?state=open&base=main&per_page=100&sort=created&direction={direction}&page={page}",
                 expect=list)
        for p in prs:
            yield {"number": p.get("number"), "title": p.get("title"), "draft": p.get("draft"),
                   "labels": p.get("labels"),
                   "base": {"ref": (p.get("base") or {}).get("ref")}, "head": {"sha": (p.get("head") or {}).get("sha")},
                   "author_association": p.get("author_association")}
        if len(prs) < 100:
            return
        page += 1


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--base", required=True, help="a local checkout of main")
    ap.add_argument("--ref", default="HEAD", help="the commit of main in --base (default HEAD)")
    ap.add_argument("--apply", action="store_true", help="close (default: dry run)")
    ap.add_argument("--limit", type=int, default=200, help="most pull requests closed in one run (default 200)")
    ap.add_argument("--no-comment", action="store_true", help="close without the comment")
    ap.add_argument("--max-pages", type=int, default=0, help="pages of 100 open pull requests to read (0: all; "
                    "with the git source, 100 listed pull requests per page)")
    ap.add_argument("--newest-first", action="store_true", help="newest pull requests first (default oldest)")
    ap.add_argument("--thorough", action="store_true", help="read the file list of every pull request, not only "
                    "those whose title names a file on main")
    ap.add_argument("--source", choices=("auto", "git", "api"), default="auto",
                    help="where the open pull requests, their files and texts are read: git (ls-remote and fetches), "
                    "api (GitHub's REST API), auto (git when --base's origin answers, default)")
    ap.add_argument("--closed-cache", help="file of pull requests known closed (\"pr<TAB>head\" rows), read and "
                    "updated: the git source does not read them again while their head is unchanged")
    ap.add_argument("--cursor", help="git sweep checkpoint (last decided PR and pass end); only --apply advances it")
    ap.add_argument("--run-seconds", type=int, default=int(os.environ.get("RUN_SECONDS") or RUN_SECONDS),
                    help="soft wall-clock budget in seconds (0: unlimited; default RUN_SECONDS env or 0); stops cleanly "
                    "before starting a new chunk or close so caches, cursor and report are saved")
    a = ap.parse_args(argv)
    shallow = is_shallow(a.base)
    if a.apply and shallow:
        ap.error("--base is a shallow clone: git fetch --unshallow first (the pull request that added a file is "
                 "read from main's history)")
    GIT.clear()
    first = a.ref
    if a.run_seconds > 0:
        GIT["deadline"] = time.monotonic() + a.run_seconds
    try:
        deadline = GIT.get("deadline")
        for attempt in range(RESTARTS + 1):
            GIT.pop("shared_moved", None)
            counts = run_sweep(a, shallow)
            a.limit -= counts.get("closed", 0) + counts.get("closed?", 0)
            if SHARED_MOVED not in counts or a.limit <= 0 or attempt == RESTARTS:
                break
            if deadline:  # run_sweep clears it during local cleanup. Bound the refresh as well as the next pass.
                if time.monotonic() >= deadline:
                    break
                GIT["deadline"] = deadline
            try:
                live = live_main()
                if not fetch_live(a.base, live):
                    break
            except (Doubt, RateLimited, FetchFailed) as e:
                print(f"not started again: {e.args[-1]}", file=sys.stderr)
                break
            a.ref = live
        return counts
    except BudgetExpired:
        if a.ref != first:   # a restart: the pass before it made progress
            return {"stopped: time bound reached": 1}
        print("stopped: time bound reached during setup", file=sys.stderr)
        return {"stopped: time bound reached during setup": 1}
    finally:
        GIT.pop("deadline", None)


def run_sweep(a, shallow):
    _cached_history_read.cache_clear()
    _main_delta.clear()
    COMPARE_BASE["path"] = a.base
    GIT.update(base=a.base, files={}, blobs={}, sweep=True)
    refsha = (git_out(a.base, "rev-parse", "--verify", a.ref + "^{commit}") or "").strip()
    try:  # files, holds and "(#N)" come from --ref: it must be main or behind it, never a branch beside it
        live = live_main()
        cmp = main_delta(refsha, live) if refsha and refsha != live else {}
        ok_ref = refsha == live or cmp.get("status") == "ahead"
    except (Doubt, RateLimited) as e:
        print(f"cannot verify --ref against main: {e.args[0]}", file=sys.stderr)
        return {"stopped: main could not be verified": 1}
    if not ok_ref:
        print(f"--ref {a.ref} ({refsha or 'unknown'}) is not main or an ancestor of it", file=sys.stderr)
        return {"stopped: --ref not on main": 1}
    FLAGGED.clear()
    if not shallow:
        try:
            FLAGGED.update(flagged_ids(a.base, refsha))
        except Doubt as e:
            print(e, file=sys.stderr)
            return {"stopped: review files unreadable": 1}
    PROOFLEN["source"] = git_out(a.base, "show", f"{refsha}:{PROOFLEN_FILE}")
    on_main = main_files(a.base, refsha)
    HELD.clear()
    try:
        HELD.update(held_prs(a.base, refsha))
    except Doubt as e:
        print(e, file=sys.stderr)
        return {"stopped: hold list unreadable": 1}
    heads = remote_heads(a.base) if a.source != "api" else None
    if heads is None and a.source == "git":
        print("listing stopped: ls-remote of refs/pull/*/head failed", file=sys.stderr)
        return {"stopped: listing failed": 1}
    GIT["on"] = heads is not None
    if GIT["on"]:
        GIT.pop("no_ls_remote", None)
    run = {"a": a, "ref": refsha, "counts": {}, "closed": 0, "known": {}, "seen_closed": {}}
    if a.closed_cache:
        run["known"] = read_cache(a.closed_cache)
    STOP.clear()
    print("pr\thead\tpath\tdecision")
    try:
        if GIT["on"]:
            with tempfile.TemporaryDirectory(prefix="sweep-heads-") as scratch:
                GIT["scratch"] = scratch
                try:
                    sweep_git(run, on_main, heads)
                finally:
                    GIT.pop("deadline", None)  # allow local cleanup even after a time stop
                    GIT.pop("scratch", None)
                    drop_head_refs(a.base)
        else:
            sweep_api(run, on_main)
    except BudgetExpired:
        reason = "stopped: time bound reached"
        if a.apply and a.cursor and GIT["on"] and not run.get("checkpointed"):
            reason = "stopped: time bound reached without checkpoint progress"
        run["counts"][reason] = 1
    save_cache(run)
    counts = run["counts"]
    if POINTS_STOP in counts and a.apply and not (run["seen_closed"] or run.get("checkpointed")):
        counts[POINTS_STOP + " without progress"] = counts.pop(POINTS_STOP)
    if GIT.get("graphql_reads"):
        print(f"GraphQL: {GIT['graphql_reads']} reads, {GIT['points']} points", file=sys.stderr)
    if run.get("early"):
        return counts
    counts["listed"] = sum(v for k, v in counts.items() if not k.startswith(("stopped", "excluded")))
    for k in sorted(counts):
        print(f"{k}\t{counts[k]}", file=sys.stderr)
    return counts


def judged(pr, on_main, base, ref, thorough):
    """judge() with its doubts and rate limits turned into a kept pull request (a rate limit also stops the run)."""
    try:
        return judge(pr, on_main, base, ref, thorough)
    except RateLimited as e:
        STOP["why"] = "rate limited"
        return "keep", "", f"rate limited, stopping: {e.args[0]}"
    except Doubt as e:
        return "keep", "", f"doubt: {e.args[0]}"
    except (KeyError, TypeError, AttributeError) as e:
        return "keep", "", f"doubt: unexpected answer ({e!r})"


def settle(run, pr, decision, path, reason):
    """Close a dead pull request (--apply) or check it against live main (dry run), then report it. False when the
    run stops here."""
    a, counts, n = run["a"], run["counts"], pr.get("number")
    head = pr_head(pr)
    try:
        if decision == "dead":
            check_budget()
        if decision == "dead" and a.apply:
            ok, why, head = close(n, head, path, not a.no_comment, run["ref"])
            decision, reason = ("closed", why) if ok else ("closed?", why) if ok is None else ("keep", why)
            run["closed"] += ok is not False
            if ok is None:
                STOP.setdefault("why", "unconfirmed close")
            elif ok and isinstance(head, str) and SHA_RE.fullmatch(head):
                run["seen_closed"][n] = head
        elif decision == "dead":
            if main_still_agrees(run["ref"], n, path):
                decision = "would close"
            else:
                decision, reason = "keep", "main changed or comparison incomplete: refresh --base"
    except RateLimited as e:
        decision, reason, STOP["why"] = "keep", f"rate limited, stopping: {e.args[0]}", "rate limited"
    except Doubt as e:
        decision, path, reason = "keep", "", f"doubt: {e.args[0]}"
    except (KeyError, TypeError, AttributeError) as e:
        decision, path, reason = "keep", "", f"doubt: unexpected answer ({e!r})"
    if decision == "keep" and GIT.get("shared_moved") and a.apply and a.cursor and GIT.get("on"):
        # the cursor must not pass this one and all the later ones: main() starts again at the new main
        print(f"{n}\t{tsv(head or '')}\t{tsv(path)}\tagain: {tsv(reason)}", flush=True)
        counts[SHARED_MOVED] = 1
        return False
    if decision == "keep" and GIT.get("unread"):
        STOP.setdefault("why", GIT["unread"])
    counts[decision] = counts.get(decision, 0) + 1
    if decision != "none":
        print(f"{n}\t{tsv(head or '')}\t{tsv(path)}\t{decision}: {tsv(reason)}",
              flush=True)
    if STOP.get("why"):
        counts["stopped: " + STOP["why"]] = 1
        return False
    return True


def at_limit(run):
    if run["a"].apply and run["closed"] >= run["a"].limit:
        run["counts"]["stopped at limit"] = 1
        return True
    return False


def sweep_api(run, on_main):
    """The open pull requests, their files and texts read from GitHub's REST API (--source api)."""
    a, counts = run["a"], run["counts"]
    listing = list_open(a.max_pages, a.newest_first)
    if a.apply:
        # each close removes a pull request from the open list and shifts every later page by one: read the whole
        # listing before the first close, so no pull request is skipped
        try:
            listing = iter(list(listing))
        except Doubt as e:
            print(f"listing stopped: {e.args[0]}", file=sys.stderr)
            run.update(counts={"stopped: listing failed": 1}, early=True)
            return
        except RateLimited as e:
            print(f"listing stopped: {e.args[0]}", file=sys.stderr)
            run.update(counts={"stopped: rate limited": 1}, early=True)
            return
    while True:
        try:
            pr = next(listing)
        except StopIteration:
            break
        except Doubt as e:  # a listing page that keeps failing: stop cleanly, the next run starts over
            print(f"listing stopped: {e.args[0]}", file=sys.stderr)
            counts["stopped: listing failed"] = 1
            break
        except RateLimited as e:
            print(f"listing stopped: {e.args[0]}", file=sys.stderr)
            counts["stopped: rate limited"] = 1
            break
        if at_limit(run):
            break
        check_budget()
        decision, path, reason = judged(pr, on_main, a.base, run["ref"], a.thorough)
        if not settle(run, pr, decision, path, reason):
            break


def sweep_git(run, on_main, heads):
    """The open pull requests from ls-remote, their files and texts from git (--source git), in chunks of CHUNK."""
    a, counts = run["a"], run["counts"]
    try:
        merged = merged_numbers(a.base, run["ref"])
    except Doubt as e:
        print(f"listing stopped: {e.args[0]}", file=sys.stderr)
        counts["stopped: listing failed"] = 1
        return
    rows = []
    for n in sorted(heads, reverse=a.newest_first):
        if n in merged:
            counts["excluded: landed on main"] = counts.get("excluded: landed on main", 0) + 1
        elif run["known"].get(n) == heads[n]:
            counts["excluded: known closed"] = counts.get("excluded: known closed", 0) + 1
        else:
            rows.append({"number": n, "head": {"sha": heads[n]}, "meta": False})
    if not rows:
        return
    cursor, end = read_cursor(a.cursor) if a.cursor else (0, 0)
    last = rows[-1]["number"]
    end = end or last
    rows = resume_order(rows, cursor, end, a.newest_first)
    if a.max_pages:
        rows = rows[:a.max_pages * 100]
    for i in range(0, len(rows), CHUNK):
        if at_limit(run):
            break
        check_budget()
        chunk = rows[i:i + CHUNK]
        run["decided"] = set()

        def checkpoint(chunk=chunk):
            save_cache(run)
            # Held and prefiltered rows may finish ahead of candidates waiting for metadata.
            # Only checkpoint the consecutive prefix, never jump over an unresolved PR.
            if a.cursor and a.apply:
                n = None
                for row in chunk:
                    if row["number"] not in run["decided"]:
                        break
                    n = row["number"]
                if n is not None:
                    boundary = end if not a.newest_first and cursor < n <= end else last
                    write_cursor(a.cursor, n, boundary)
                    run["checkpointed"] = True
            run["saved_at"] = time.monotonic()

        run["checkpoint"] = checkpoint
        run["saved_at"] = time.monotonic()
        try:
            going = sweep_chunk(run, on_main, chunk)
        except FetchFailed as e:
            print(f"listing stopped: git fetch {e.args[0]} ({e.args[1]})", file=sys.stderr)
            counts["stopped: git fetch " + e.args[0]], going = 1, False
        except RateLimited as e:
            print(f"stopped: {e.args[0]}", file=sys.stderr)
            counts["stopped: rate limited"], going = 1, False
        except PointsLow as e:
            print(f"stopped: {e.args[0]}", file=sys.stderr)
            counts[POINTS_STOP], going = 1, False
        except Doubt as e:
            print(f"stopped: {e.args[0]}", file=sys.stderr)
            counts["stopped: main could not be read"], going = 1, False
        finally:
            checkpoint()   # after every chunk too: a cancelled or stopped run keeps what it learned
        if not going:
            return


def save_cache(run):
    path = run["a"].closed_cache
    if path and (len(run["seen_closed"]) != run.get("saved", -1) or not os.path.exists(path)):
        write_cache(path, {**run["known"], **run["seen_closed"]})
        run["saved"] = len(run["seen_closed"])


def open_only(run, prs):
    """prs without those GitHub says are closed or merged at that head, which go to the closed cache. ls-remote lists
    every pull request ever opened, so most of a chunk is closed: 4 GraphQL reads spare the fetch and the judging of
    those, now and in every later run. One GraphQL does not answer stays in (its metadata is read before a close)."""
    if not run["a"].closed_cache or run.get("no_states"):
        return prs
    closed = set()
    for i in range(0, len(prs), STATE_BATCH):
        if GIT.get("states", 0) >= STATE_MAX or GIT.get("points_low"):
            break
        GIT["states"] = GIT.get("states", 0) + 1
        part = prs[i:i + STATE_BATCH]
        try:
            repo = graphql(" ".join(f"p{pr['number']}: pullRequest(number: {int(pr['number'])}) {{ state headRefOid }}"
                                    for pr in part))
        except Doubt as e:
            print(f"states not read ahead: {e.args[0]}", file=sys.stderr)
            run["no_states"] = True   # the rest of this run judges every pull request, as before
            break
        for pr in part:
            node, n = repo.get(f"p{pr['number']}") if isinstance(repo, dict) else None, pr["number"]
            if (isinstance(node, dict) and node.get("state") in ("CLOSED", "MERGED")
                    and node.get("headRefOid") == pr["head"]["sha"]):
                closed.add(n)
                run["seen_closed"][n] = pr["head"]["sha"]
                run["decided"].add(n)
    if closed:
        run["counts"]["excluded: not open"] = run["counts"].get("excluded: not open", 0) + len(closed)
    left = [pr for pr in prs if pr["number"] not in closed]
    if left:   # closing one takes another GraphQL read: stop before fetching and judging any
        points_left()
    return left


def sweep_chunk(run, on_main, prs):
    """One chunk of git-listed pull requests; False when the run stops."""
    a, ref, counts, base = run["a"], run["ref"], run["counts"], run["a"].base

    def emit(pr, *verdict):
        if at_limit(run):
            return False
        if not settle(run, pr, *verdict):
            return False
        run["decided"].add(pr["number"])
        if time.monotonic() - run["saved_at"] >= SAVE_SECONDS:   # a job killed inside a chunk keeps its progress
            run["checkpoint"]()
        return True

    todo = []
    for pr in prs:
        if pr["number"] in HELD:
            if not emit(pr, *judged(pr, on_main, base, ref, True)):
                return False
        else:
            todo.append(pr)
    todo = open_only(run, todo)
    if todo and not a.thorough:
        # the head commit's subject ("proof: <id>") stands for the title: read for every head, commits only
        subjects = head_subjects(base, [pr["head"]["sha"] for pr in todo])
        if not subjects:
            print("listing stopped: head commits could not be fetched", file=sys.stderr)
            counts["stopped: git fetch failed"] = 1
            return False
        chosen = []
        for pr in todo:
            subject = subjects.get(pr["head"]["sha"])
            if subject is not None and not preselected(subject, on_main):
                counts["none"] = counts.get("none", 0) + 1
                run["decided"].add(pr["number"])
            else:   # preselected, or a head whose commit did not arrive: its fetch below decides
                chosen.append(pr)
        todo = chosen
    if not todo:
        return True
    shas = [pr["head"]["sha"] for pr in todo]
    ok_heads = fetch_heads(base, shas)
    if not ok_heads and not any(have_commit(base, h) for h in shas):
        print("listing stopped: heads could not be fetched", file=sys.stderr)
        counts["stopped: git fetch failed"] = 1
        return False
    pairs = []
    for pr in todo:
        sha = pr["head"]["sha"]
        files = git_files(sha) if have_commit(base, sha) else None
        if files and len(files) == 1 and files[0]["filename"] in on_main:
            pairs.append((sha, files[0]["filename"]))
    prefetch_blobs(base, ref, pairs)
    pending = []
    for pr in todo:
        if at_limit(run):
            return False
        check_budget()
        decision, path, reason = judged(pr, on_main, base, ref, True)
        if decision == "dead":
            pending.append((pr, path, reason))
            # Settle the very first row before doing hundreds more judgments. Otherwise
            # a slow first chunk can time out at the same candidate every day.
            # Settle a full metadata batch at once too: closes start early and the cursor moves on.
            if (len(pending) >= META_BATCH
                    or a.apply and a.cursor and not run.get("checkpointed") and pr is prs[0]):
                if not settle_pending(run, pending, emit):
                    return False
                pending.clear()
        elif not emit(pr, decision, path, reason):
            return False
    return not pending or settle_pending(run, pending, emit)


def settle_pending(run, pending, emit):
    check_budget()
    try:
        metas = pr_meta([pr["number"] for pr, _, _ in pending])
    except RateLimited as e:
        STOP["why"] = "rate limited"
        pr, path, _ = pending[0]
        settle(run, pr, "keep", path, f"rate limited, stopping: {e.args[0]}")
        return False
    for pr, path, reason in pending:
        n, sha = pr["number"], pr["head"]["sha"]
        meta = metas.get(n)
        if not isinstance(meta, dict):
            if GIT.get("rest", 0) >= META_REST_MAX:
                GIT["unread"] = "metadata could not be read"
            verdict = ("keep", path, "doubt: pull request metadata unreadable")
        elif meta.get("state") == "closed":
            verdict = ("none", path, "not open")
            if pr_head(meta) == sha:
                run["seen_closed"][n] = sha
        elif meta.get("state") != "open":
            verdict = ("keep", path, "doubt: pull request state unreadable")
        elif (meta.get("base") or {}).get("ref") != "main":
            verdict = ("none", path, "not into main")
        elif pr_head(meta) != sha:
            verdict = ("keep", path, "head changed since it was listed")
        else:
            verdict = meta_verdict(meta) or ("dead", path, reason)
            pr = {**meta, "number": n}
        if not emit(pr, *verdict):
            return False
    return True


def tsv(x):
    """A field of the report: control characters (tab, newline, escape) from a pull request's file name escaped."""
    return re.sub(r"[\x00-\x1f\x7f]", lambda m: "\\x%02x" % ord(m.group()), str(x))


def failed(counts):
    """A limit or a productive time or points stop is normal. Fail on errors and stalled checkpoints."""
    normal = ("stopped at limit", "stopped: time bound reached", POINTS_STOP)
    return bool(counts.get("closed?")) or any(k.startswith("stopped") and k not in normal for k in counts)


if __name__ == "__main__":
    sys.exit(1 if failed(main()) else 0)
