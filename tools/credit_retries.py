"""Checkpoint and retry merger credits, including exact grouped merge receipts."""
import datetime
import json
import os
import re
from pathlib import Path
import signal
import subprocess
import sys
import time
import tempfile

# Failed tries carried over a hand-over: "COUNT RECORD" lines, written by `snapshot TRIES_OUT` into the merger-state
# checkpoint and restored next to the inbox by state_load (tools/merger_loop.sh). Without them every new runner
# started with an empty attempt journal and retried the same lowest-numbered records first: the ~900 oldest records,
# which keep failing (mostly step_not_registered_yet), took every pass of every job, and the rest of the list was
# never retried at all (12,600 records on 1 Dec, nothing above #55,000 ever reached).
TRIES = "credit_tries.txt"
ERROR_RE = re.compile(rb'"error":"([a-z_]{1,40})"')


def records(path):
    try:
        stream = path.open("rb")
    except FileNotFoundError:
        return
    with stream:
        for line in stream:
            # An interrupted write or a concurrent append cannot confirm a PR.
            if line.endswith(b"\n"):
                yield line[:-1]


def receipt(record):
    fields = record.split(b" ")
    if (len(fields) == 3 and re.fullmatch(rb"[1-9][0-9]{0,8}", fields[0])
            and all(re.fullmatch(rb"[0-9a-f]{40}", oid) for oid in fields[1:])):
        return fields
    return None


def pending(root):
    inbox = Path(os.environ["CREDIT_RETRY_FILE"])
    waiting = {}
    # A reload from the old dispatcher may have removed its active batch from
    # the inbox. The old worker can finish it too. Site credits are idempotent.
    exact_numbers = set()
    for path in (inbox, root / "credit_todo.txt"):
        for record in records(path):
            if record.isdigit():
                waiting[record] = None
            elif (fields := receipt(record)) is not None:
                exact_numbers.add(fields[0])
                waiting[record] = None
    for number in exact_numbers:
        waiting.pop(number, None)
    tries = {}
    for event in records(root / "credit_attempts.log"):
        kind, _, record = event.partition(b" ")
        if record in waiting:
            if kind == b"done":
                del waiting[record]
            elif kind == b"try":
                tries[record] = tries.get(record, 0) + 1
    # Failed tries of earlier runners (the checkpoint's credit_tries.txt, see TRIES). They only order the list:
    # a count never adds, removes or confirms a record, and an unreadable or malformed line is simply ignored.
    for line in records(root / TRIES):
        count, _, record = line.partition(b" ")
        if record in waiting and re.fullmatch(rb"[1-9][0-9]{0,5}", count):
            tries[record] = tries.get(record, 0) + int(count)
    # Fewest failed tries first (a failed or interrupted retry gives other PRs a turn), then parents first: a
    # reduction's children are merged after it (higher PR number), and their credit fails with
    # step_not_registered_yet until the parent's is recorded, so one pass in this order settles a whole chain.
    order = sorted(waiting, key=lambda r: (tries.get(r, 0), int(r.split(b" ")[0])))
    return {record: tries.get(record, 0) for record in order}


def batch_limit(root):
    """The existing 30 serial retries remain the baseline throughout the trial."""
    try:
        control = (root / "base/.github/merger-credit-retries").read_text().split()
    except (OSError, UnicodeError):
        return 0
    if (root / "budget_low").exists() or len(control) != 3:
        return 0
    mode, limit, expiry = control
    if (mode != "batch" or limit not in ("30", "60") or not re.fullmatch(r"[1-9][0-9]{9}", expiry)
            or time.time() >= int(expiry)):
        return 0
    return int(limit)


def merged_input(repo, number, row):
    # credit.sh and ledger_entry.py consume this subset of the REST PR and
    # files responses. Any incomplete or different kind of PR uses REST.
    if not isinstance(row, dict):
        return None
    author = row.get("author") or {}
    sha = (row.get("mergeCommit") or {}).get("oid") or ""
    files = row.get("files") or {}
    nodes = files.get("nodes") or []
    if (row.get("number") != int(number) or row.get("merged") is not True
            or row.get("url") != f"https://github.com/{repo}/pull/{int(number)}"
            or row.get("baseRefName") != "main" or author.get("__typename") != "User"
            or not author.get("login") or not re.fullmatch(r"[0-9a-f]{40}", sha)
            or not row.get("mergedAt") or not row.get("createdAt") or not isinstance(row.get("body"), str)
            or row.get("changedFiles") != 1 or files.get("totalCount") != 1 or len(nodes) != 1):
        return None
    file = nodes[0] or {}
    status = file.get("changeType")
    path = file.get("path") or ""
    if (not re.fullmatch(r"(proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean", path)
            or not (status == "ADDED" or (status == "MODIFIED" and path.startswith("proofs/")))):
        return None
    pr = dict(number=int(number), merged=True, merge_commit_sha=sha, base={"ref": "main"},
              user={"login": author["login"]}, body=row["body"], html_url=row["url"],
              created_at=row["createdAt"], merged_at=row["mergedAt"])
    return pr, [{"filename": path, "status": status.lower()}]


def batch_inputs(numbers, *, exact=None, deadline=None, report=None):
    """{number: merged_input} for the merged pull requests GraphQL shows, read in ONE query (and the seal reads of
    landed_by_seal). r7: deadline (time.monotonic()) ends every GraphQL read of the call, the seal chain's included
    (each read's own timeout is cut to it; none starts within a second of it); report (a dict) gets "throttled": True
    when a read was throttled (HTTP 403, 429 or 5xx, a timeout, RATE_LIMITED, or rateLimit.remaining under the floor):
    the caller then sends no REST read in its place (tools/writer_credit.py). Seal recoveries verified before a failed
    read are kept."""
    repo = os.environ.get("REPO", "")
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo):
        return {}
    numbers = [n for n in numbers if re.fullmatch(rb"[1-9][0-9]{0,8}", n)]
    if not numbers:
        return {}
    fields = """number merged mergedAt createdAt baseRefName mergeCommit { oid } url
                author { __typename login } body changedFiles files(first:2) { totalCount nodes { path changeType } }"""
    if exact is not None:
        fields += " headRefOid"
    aliases = " ".join(f"p{int(n)}:pullRequest(number:{int(n)}){{{fields}}}" for n in numbers)
    query = ('query($owner:String!,$name:String!){ rateLimit{remaining} '
             'repository(owner:$owner,name:$name){ nameWithOwner ' + aliases + ' }}')
    owner, name = repo.split("/")
    payload = {"query": query, "variables": {"owner": owner, "name": name}}
    try:
        # Use the same exported gh wrapper and App budget as direct credit reads.
        response = graphql(payload, deadline)
        data = response["data"]
        result = data["repository"]
        if response.get("errors") or result["nameWithOwner"] != repo:
            return {}
        entries, sealed = {}, {}
        for number in numbers:
            row = result.get(f"p{int(number)}")
            entry = merged_input(repo, number, row)
            if entry and (exact is None or (row.get("headRefOid"), entry[0]["merge_commit_sha"]) == exact.get(number)):
                entries[number] = entry
            elif entry and exact is not None and exact.get(number) and row.get("headRefOid") == exact[number][0]:
                sealed[number] = entry
        if sealed:
            # (r7: landed_by_seal never raises; a failed or throttled read keeps what it verified before it)
            entries.update(landed_by_seal(repo, owner, name, sealed, exact, deadline=deadline, report=report))
        return entries
    except Throttled:
        noted(report)
        return {}
    except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.SubprocessError):
        return {}


# r7: GitHub's throttling. A GraphQL read answered HTTP 403, 429 or 5xx, one that timed out, one GraphQL answers
# RATE_LIMITED, or one that leaves less than RATE_FLOOR points is "throttled", distinct from "missing" (no such merge):
# no further GraphQL read in this process for THROTTLE_SECONDS (a cheap backoff: the rest of the pass), and the caller
# sends no REST read in its place (tools/writer_credit.py: the REST walk of a seal chain is up to 32 more calls).
GRAPHQL_SECONDS = 15
RATE_FLOOR = 1000
THROTTLE_SECONDS = 60
_throttled_until = [0.0]
THROTTLED_RE = re.compile(r"HTTP (403|429|5[0-9][0-9])|rate limit|timed out", re.I)


class Throttled(Exception):
    """A GraphQL read GitHub throttled (or that would start inside the backoff): no REST read in its place."""


def noted(report):
    if isinstance(report, dict):
        report["throttled"] = True


def throttle():
    _throttled_until[0] = time.monotonic() + THROTTLE_SECONDS
    return Throttled()


def graphql(payload, deadline=None):
    """One `gh api graphql` read: the parsed answer. Raises Throttled (and starts the backoff) when GitHub throttles it,
    ValueError when the deadline leaves no time for it, and the usual errors for anything else."""
    now = time.monotonic()
    if now < _throttled_until[0]:
        raise Throttled()
    seconds = GRAPHQL_SECONDS if deadline is None else min(GRAPHQL_SECONDS, deadline - now)
    if seconds < 1:
        raise ValueError("no time left for a GraphQL read")
    try:
        # (r11: in a session of its own, killed whole at its time (run_capped): subprocess.run's timeout killed the gh
        # only, and what it had started read on past the deadline)
        output = run_capped(["bash", "-c", "gh api graphql --input -"], seconds, input=json.dumps(payload),
                            text=True, check=True)
    except subprocess.TimeoutExpired:
        raise throttle() from None
    except subprocess.CalledProcessError as error:
        if THROTTLED_RE.search(f"{error.stderr or ''} {error.stdout or ''}"):
            raise throttle() from None
        raise
    response = json.loads(output.stdout)
    errors = response.get("errors") if isinstance(response, dict) else None
    if isinstance(errors, list) and any(isinstance(e, dict) and e.get("type") == "RATE_LIMITED" for e in errors):
        raise throttle()
    if response["data"]["rateLimit"]["remaining"] < RATE_FLOOR:
        raise throttle()
    return response


# r6: the publisher's identity (tools/writer_publish.py BOT): a seal and its chain are authored AND committed by it.
BOT_EMAIL = "41898282+github-actions[bot]@users.noreply.github.com"
# r6: reads down a seal's first-parent chain to S (one GraphQL read per step, all pull requests of the step at once).
SEAL_CHAIN_READS = 16


def utc_time(value):
    """A GraphQL commit time as GitHub's merged_at writes it ("YYYY-MM-DDTHH:MM:SSZ", UTC), or None."""
    if not isinstance(value, str) or not re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}"
                                                      r"(?:\.[0-9]+)?(?:Z|[+-][0-9]{2}:[0-9]{2})", value):
        return None
    try:
        when = datetime.datetime.strptime(re.sub(r"\.[0-9]+", "", value), "%Y-%m-%dT%H:%M:%S%z")
    except ValueError:
        return None
    return when.astimezone(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def read_commits(repo, owner, name, oids, deadline=None):
    """{oid: commit} for oids in ONE GraphQL read (message, tree, committedDate, author and committer emails, first
    parent and parent count), or None when the read fails or is not this repository's. r7: raises Throttled when GitHub
    throttles it (graphql); never anything else."""
    oids = list(oids)
    if any(not re.fullmatch(r"[0-9a-f]{40}", oid or "") for oid in oids):
        return None
    variables = {"owner": owner, "name": name, **{f"c{i}": oid for i, oid in enumerate(oids)}}
    # (message, not messageHeadline: GitHub may cut a headline over 72 characters, and a seal's subject is longer)
    parts = [f"c{i}:object(oid:$c{i}){{ ... on Commit {{ message tree {{ oid }} committedDate "
             "author { email } committer { email } parents(first:1) { totalCount nodes { oid } } } }"
             for i in range(len(oids))]
    query = ("query($owner:String!,$name:String!," + ",".join(f"$c{i}:GitObjectID!" for i in range(len(oids)))
             + "){ rateLimit{remaining} repository(owner:$owner,name:$name){ nameWithOwner " + " ".join(parts) + " }}")
    try:
        response = graphql({"query": query, "variables": variables}, deadline)
        data = response["data"]
        result = data["repository"]
        if response.get("errors") or result["nameWithOwner"] != repo:
            return None
        return {oid: result.get(f"c{i}") or {} for i, oid in enumerate(oids)}
    except Throttled:
        raise
    except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.SubprocessError):
        return None


def seal_of(seal, landing_oid, tree):
    """seal's first parent when seal is a seal of S (landing_oid): authored and committed by the bot, at least two
    parents, S's tree, subject "[seal] <k> pull requests landed in <S>"; else None."""
    headline = seal.get("message").split("\n", 1)[0] if isinstance(seal.get("message"), str) else None
    parents = seal.get("parents") or {}
    nodes = parents.get("nodes") or []
    first = (nodes[0] or {}).get("oid") if nodes else None
    if ((seal.get("author") or {}).get("email") == BOT_EMAIL and (seal.get("committer") or {}).get("email") == BOT_EMAIL
            and type(parents.get("totalCount")) is int and parents["totalCount"] >= 2
            and isinstance(first, str) and re.fullmatch(r"[0-9a-f]{40}", first)
            and (seal.get("tree") or {}).get("oid") == tree and isinstance(headline, str)
            and re.fullmatch(r"\[seal\] [0-9]+ pull requests landed in " + landing_oid, headline)):
        return first
    return None


def landed_by_seal(repo, owner, name, entries, exact, deadline=None, report=None):
    """.github/landing-batch (tools/writer_publish.py land_plan): the store names the turn's ONE content commit S as
    a pull request's landing, and GitHub names one of the seals pushed with it (the commits after S with S's tree,
    whose parents make the heads ancestors of main) as its merge commit. Such an entry stands, with S as its
    merge_commit_sha (the credit reads the file at S) and S's own committedDate as its merged_at (r6: never GitHub's
    merged_at, which is one time for every landing of the pull request), only when GraphQL shows: S is a one-parent
    commit whose subject starts "[land] ", and GitHub's merge commit and every commit down its first-parent chain to S
    (r6: SEAL_CHAIN_READS reads at most) is a seal of S (seal_of: the bot's as author and committer, at least two
    parents, S's tree exactly, the subject "[seal] <k> pull requests landed in <S>"; any seal of S: GitHub may name a
    later seal of the same push than the one with the head as a parent; the pull request is merged at the expected
    head either way). Anything else (a provisional merge commit, another landing, a chain that does not reach S): no
    entry, as before. entries: {number: merged_input of a pull request whose head is the expected one but whose merge
    is not}. Each commit is read once, however many pull requests name it. r7: never raises: a read that fails or is
    throttled (report["throttled"]) ends the walk, and the entries verified before it stand; SEAL_CHAIN_READS reads at
    most after the first, none of them wasted on a last step that would not look at it."""
    wanted = sorted(entries)
    oids = list(dict.fromkeys(oid for number in wanted
                              for oid in (entries[number][0]["merge_commit_sha"], exact[number][1])))
    try:
        commits = read_commits(repo, owner, name, oids, deadline)
    except Throttled:
        noted(report)
        return {}
    if commits is None:
        return {}
    found, pending = {}, {}
    for number in wanted:
        landing_oid = exact[number][1]
        landing = commits[landing_oid]
        tree = (landing.get("tree") or {}).get("oid")
        at = utc_time(landing.get("committedDate"))
        # (r9: S is the publisher's, as credit.sh's REST check requires: authored AND committed by the bot)
        if (isinstance(landing.get("message"), str) and landing["message"].startswith("[land] ")
                and (landing.get("author") or {}).get("email") == BOT_EMAIL
                and (landing.get("committer") or {}).get("email") == BOT_EMAIL
                and (landing.get("parents") or {}).get("totalCount") == 1 and isinstance(tree, str)
                and re.fullmatch(r"[0-9a-f]{40}", tree) and at):
            pending[number] = (entries[number][0]["merge_commit_sha"], tree, at)
    for step in range(SEAL_CHAIN_READS + 1):
        unread = set()
        for number, (link, tree, at) in list(pending.items()):
            landing_oid = exact[number][1]
            first = seal_of(commits[link], landing_oid, tree)
            if first is None:
                del pending[number]
            elif first == landing_oid:
                del pending[number]
                pr, files = entries[number]
                found[number] = (dict(pr, merge_commit_sha=landing_oid, merged_at=at), files)
            else:
                pending[number] = (first, tree, at)
                if first not in commits:
                    unread.add(first)
        # (r7: no read on the last step: nothing would look at it)
        if not pending or step == SEAL_CHAIN_READS:
            break
        if unread:
            try:
                more = read_commits(repo, owner, name, sorted(unread), deadline)
            except Throttled:
                noted(report)
                break
            if more is None:
                break
            commits.update(more)
    return found


# r9: a retry pass ends by its own deadline (CREDIT_RETRY_SECONDS, 270: the merger stops it at 300), and so does every
# credit.sh it starts: cut at the time left (CHILD_SECONDS, 60, at most; the bulk send BULK_SECONDS, 120) and told the
# deadline (CREDIT_DEADLINE: its GitHub reads, and its ledger's raw read, end by it); none started with under
# MIN_SECONDS left. The GraphQL inputs read ends by it too.
RETRY_SECONDS = 270
CHILD_SECONDS = 60
BULK_SECONDS = 120
MIN_SECONDS = 5


def pass_deadline():
    value = os.environ.get("CREDIT_RETRY_SECONDS", "")
    seconds = int(value) if re.fullmatch(r"[1-9][0-9]{0,4}", value) else RETRY_SECONDS
    return time.monotonic() + seconds


def session_members(session):
    """The live processes of this session (/proc), and their descendants: GNU timeout (credit.sh's `timeout 20 git`,
    `timeout 40 python3 ledger_entry.py`) moves itself and its command to a process group of its own, which a killpg of
    the script's group misses, but it stays in the session the script was started in. Children whose parent was killed
    keep the session too. Empty where there is no /proc. (r10: moved here from tools/writer_credit.py, which imports it,
    so that the retry pass's children and the sweep's (run_session) are stopped the same way.)"""
    stats = {}
    try:
        entries = os.listdir('/proc')
    except OSError:
        return set()
    for entry in entries:
        if not entry.isdigit():
            continue
        try:
            fields = Path(f'/proc/{entry}/stat').read_text().rsplit(')', 1)[1].split()
            stats[int(entry)] = (fields[0], int(fields[1]), int(fields[3]))   # state, parent, session
        except (OSError, ValueError, IndexError):
            continue
    members = {pid for pid, (state, _, sid) in stats.items() if sid == session and state != 'Z'}
    grew = True
    while grew:   # (a descendant that started a session of its own is still found through its parent)
        more = {pid for pid, (state, parent, _) in stats.items()
                if parent in members and pid not in members and state != 'Z'}
        members |= more
        grew = bool(more)
    return members


def alive(pid):
    """Whether pid runs (a zombie does not)."""
    try:
        return Path(f'/proc/{pid}/stat').read_text().rsplit(')', 1)[1].split()[0] != 'Z'
    except (OSError, IndexError):
        return False


def kill_session(leader, known=()):
    """SIGKILL the process group and session `leader` heads (start_new_session) and every descendant, until none is
    left (a process that forked while the first kills went out is found on the next round). r10: the descendants are
    listed BEFORE the first kill (and `known`, listed by the caller earlier, are killed too): a descendant in a session
    of its own is found only through its parent, and once that parent is killed it is reparented and lost."""
    members = (set(known) | session_members(leader)) - {os.getpid()}
    try:
        os.killpg(leader, signal.SIGKILL)
    except OSError:
        pass
    for _ in range(10):
        if not members:
            return
        for pid in members:
            try:
                os.kill(pid, signal.SIGKILL)
            except OSError:
                pass
        members = session_members(leader) - {os.getpid()}


def run_capped(command, seconds, *, input=None, check=False, capture_output=None, **options):
    """subprocess.run in its own session, killed whole after `seconds`: a timeout must also stop the curl, gh, git or
    python a script started (subprocess.run's timeout kills only the script, and its children read on), including the
    ones GNU timeout put in a process group of their own (round 3: kill_session). r10: stdout/stderr may be given (the
    default is a pipe for each). r11 (Codex/Neon P1): subprocess.run's own keywords are taken as subprocess.run takes
    them (check raises CalledProcessError; capture_output is the default pipes), never handed to Popen: r10 passed
    check=False through, and every bulk flush died of a TypeError."""
    streams = dict(stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    streams.update((k, options.pop(k)) for k in ('stdout', 'stderr') if k in options)
    with subprocess.Popen(command, start_new_session=True, **streams, **options) as process:
        try:
            stdout, stderr = process.communicate(input, timeout=seconds)
        except subprocess.TimeoutExpired:
            kill_session(process.pid)
            try:
                process.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                pass   # a child that left the group holds the pipes: give up on its output
            raise
    if check and process.returncode:
        raise subprocess.CalledProcessError(process.returncode, command, stdout, stderr)
    return subprocess.CompletedProcess(command, process.returncode, stdout, stderr)


def run_session(seconds, command, grace=10):
    """r10 (Codex/Neon 4, the credit sweep's children, tools/batch_pr.sh --sweep through `credit_retries.py session`):
    the command in a session of its own, its output the caller's, stopped whole at `seconds`: SIGTERM to every process
    of the session and their descendants, then, `grace` seconds later, kill_session. 124 when it was cut (as GNU
    timeout says), else its status."""
    with subprocess.Popen(command, start_new_session=True) as process:
        try:
            return process.wait(timeout=seconds)
        except subprocess.TimeoutExpired:
            members = session_members(process.pid) - {os.getpid()}
            for pid in members:
                try:
                    os.kill(pid, signal.SIGTERM)
                except OSError:
                    pass
            deadline = time.monotonic() + grace
            while time.monotonic() < deadline and any(alive(pid) for pid in members):
                time.sleep(0.2)
            kill_session(process.pid, members)
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
            return 124


def child_run(cmd, deadline, cap=CHILD_SECONDS, **kw):
    """A credit.sh by the pass's deadline: None (not started) with under MIN_SECONDS left; a run that outlives its time
    is "no answer" (status 124), as GNU timeout would say. r10 (Codex/Neon 4): in a session of its own (run_capped),
    killed whole at its time: subprocess.run's timeout killed credit.sh only, and the git, gh, curl or python it had
    started (GNU timeout's own process groups included) read on past the pass's deadline."""
    left = deadline - time.monotonic()
    if left < MIN_SECONDS:
        return None
    seconds = min(cap, left)
    kw["env"] = {**kw.get("env", os.environ), "CREDIT_DEADLINE": str(int(time.time() + seconds))}
    try:
        return run_capped(cmd, seconds, **kw)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(cmd, 124, stdout=b"")


def credit_acknowledged(result):
    try:
        return result.returncode == 0 and json.loads(result.stdout).get("ok") is True
    except (ValueError, TypeError, AttributeError):
        return False


def retry_plan(root, waiting):
    """Both transports share the existing budget and exact-receipt reservation."""
    limit = batch_limit(root)
    # Reserve a small share of the ordinary budget to recover new atomic
    # receipts even when older, one-number retries have their own backlog.
    exact = {}
    for record in waiting:
        if (fields := receipt(record)) is not None:
            number, head, sha = fields
            exact.setdefault(number, (record, head, sha))
            if len(exact) == 5:
                break
    numbers = [*exact, *(record for record in waiting if record.isdigit())][:max(30, limit)]
    return limit, exact, numbers


def retry(root, waiting):
    work = root / "credit_retry_work"
    work.mkdir(exist_ok=True)
    limit, exact, numbers = retry_plan(root, waiting)
    outcomes = {}
    deadline = pass_deadline()
    try:
        if os.environ.get("OMA_CREDIT_BATCH") == "1":
            retry_bulk(root, work, limit, exact, numbers, outcomes, deadline)
        else:
            attempt(root, work, limit, exact, numbers, outcomes, deadline)
    finally:
        # One line per pass, whatever ended it: what the retries cost and why they failed (the site's error code,
        # "no_answer" when credit.sh stopped before the site answered, e.g. a GitHub read).
        summary = " ".join(f"{k}={v}" for k, v in sorted(outcomes.items(), key=lambda kv: (-kv[1], kv[0])))
        try:
            with (root / "merger_out.txt").open("a") as log:
                print(f"{time.strftime('%H:%M:%S', time.gmtime())} credit retry pass: {len(waiting)} waiting, "
                      f"{sum(outcomes.values())} attempted: {summary or 'nothing'}", file=log)
        except OSError:
            pass


def outcome(result, confirmed, exact):
    if confirmed:
        return "ok"
    if result.returncode == 0:
        # An exact receipt stays until the site acknowledges it; a one-number record is done (final refusal).
        return "unconfirmed" if exact else "final"
    found = ERROR_RE.search(result.stdout or b"")
    return found.group(1).decode("ascii") if found else "no_answer"


def attempt(root, work, limit, exact, numbers, outcomes, deadline=None):
    deadline = pass_deadline() if deadline is None else deadline
    confirmations = 0
    attempts = 0
    env = {**os.environ, "CREDIT_RETRY_FILE": os.devnull}
    with (root / "credit_attempts.log").open("ab", buffering=0) as journal:
        for offset in range(0, len(numbers), 10):
            chunk = numbers[offset:offset + 10]
            active_limit = batch_limit(root) if limit else 0
            if offset >= 30 and (offset >= active_limit or confirmations < 24):
                break
            inputs = batch_inputs([number for number in chunk if number not in exact],
                                  deadline=deadline) if active_limit else {}
            for number in chunk:
                extra = attempts >= 30
                if extra and (number not in inputs or batch_limit(root) <= attempts):
                    return attempts
                if deadline - time.monotonic() < MIN_SECONDS:
                    outcomes["no_time"] = outcomes.get("no_time", 0) + 1
                    return attempts
                call_env = env
                record = number
                if number in exact:
                    record, head, sha = exact[number]
                    call_env = {**env, "CREDIT_EXPECT_HEAD": head.decode("ascii"),
                                "CREDIT_EXPECT_MERGE": sha.decode("ascii")}
                elif number in inputs:
                    pr, files = inputs[number]
                    (work / "retry-pr.json").write_text(json.dumps(pr))
                    (work / "retry-files.json").write_text(json.dumps(files))
                    call_env = {**env, "MERGE_SHA": pr["merge_commit_sha"], "CREDIT_PR": str(work / "retry-pr.json"),
                                "CREDIT_FILES": str(work / "retry-files.json")}
                started = time.monotonic()
                journal.write(b"try " + record + b"\n")
                result = child_run(["bash", root / "base/tools/credit.sh", number], deadline, cwd=work,
                                   env=call_env, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
                if result is None:
                    result = subprocess.CompletedProcess([], 124, stdout=b"")
                attempts += 1
                confirmed = credit_acknowledged(result)
                kind = outcome(result, confirmed, number in exact)
                outcomes[kind] = outcomes.get(kind, 0) + 1
                if confirmed or (number not in exact and result.returncode == 0):
                    journal.write(b"done " + record + b"\n")
                # credit.sh also returns zero for a final refusal. Only a site
                # acknowledgement can expand the retry budget beyond the usual 30.
                if active_limit:
                    confirmations += int(confirmed)
                    if extra and not confirmed:
                        return attempts
                if number in inputs:
                    time.sleep(max(0, 1 - (time.monotonic() - started)))
            if active_limit:
                with (root / "merger_out.txt").open("a") as log:
                    print(f"credit retries: {attempts} attempted, {confirmations} acknowledged, "
                          f"{len(inputs)}/{len(chunk)} batched inputs in this group", file=log)
    return attempts


def retry_bulk(root, work, limit, exact, numbers, outcomes, deadline=None):
    """Batch transport under the serial path's 30 / guarded-60 GitHub policy.

    Flush each baseline group before measuring success. Beyond 30, send one at a
    time so the first unconfirmed credit stops the pass, just like attempt().
    """
    tool = root / "base/tools/credit.sh"
    deadline = pass_deadline() if deadline is None else deadline
    confirmations = attempts = 0
    with tempfile.TemporaryDirectory(prefix="batch-", dir=work) as temp, \
            (root / "credit_attempts.log").open("ab", buffering=0) as journal:
        directory = Path(temp)
        entries, records_by_id = [], {}
        last_flush = time.monotonic()

        def flush():
            nonlocal last_flush, confirmations
            if not entries:
                return True
            source, output = directory / "items.jsonl", directory / "results.jsonl"
            source.write_text("".join(json.dumps(entry) + "\n" for entry in entries))
            output.write_text("")
            if child_run(["bash", tool, "--batch", source, output], deadline, BULK_SECONDS, cwd=directory,
                         env={**os.environ, "CREDIT_RETRY_FILE": os.devnull}) is None:
                # (r9: no time left to send them: none is done, the next pass prepares them again)
                outcomes["no_time"] = outcomes.get("no_time", 0) + len(entries)
                entries.clear()
                records_by_id.clear()
                return False
            answers = {}
            for line in records(output):
                try:
                    answer = json.loads(line)
                    if isinstance(answer, dict) and isinstance(answer.get("id"), str):
                        answers[answer["id"]] = answer
                except (ValueError, TypeError):
                    pass
            all_confirmed = True
            for ident, (record, is_exact) in records_by_id.items():
                answer = answers.get(ident, {})
                state = answer.get("state", "owed")
                confirmed = state == "ok"
                if confirmed:
                    kind = "ok"
                elif state == "refused":
                    kind = "unconfirmed" if is_exact else "final"
                else:
                    body = answer.get("body")
                    kind = body.get("error", "no_answer") if isinstance(body, dict) else "no_answer"
                outcomes[kind] = outcomes.get(kind, 0) + 1
                if confirmed or (state == "refused" and not is_exact):
                    journal.write(b"done " + record + b"\n")
                if active_limit:
                    confirmations += int(confirmed)
                all_confirmed &= confirmed
            entries.clear()
            records_by_id.clear()
            last_flush = time.monotonic()
            return all_confirmed

        for offset in range(0, len(numbers), 10):
            chunk = numbers[offset:offset + 10]
            active_limit = batch_limit(root) if limit else 0
            if offset >= 30 and (offset >= active_limit or confirmations < 24):
                break
            inputs = batch_inputs([number for number in chunk if number not in exact],
                                  deadline=deadline) if active_limit else {}
            for number in chunk:
                extra = attempts >= 30
                if extra and (number not in inputs or batch_limit(root) <= attempts):
                    return attempts
                if deadline - time.monotonic() < MIN_SECONDS:
                    outcomes["no_time"] = outcomes.get("no_time", 0) + 1
                    flush()
                    return attempts
                record = number
                item_dir = directory / str(attempts)
                item_dir.mkdir()
                payload = item_dir / "payload.json"
                env = {**os.environ, "CREDIT_RETRY_FILE": os.devnull, "CREDIT_PREPARE": str(payload)}
                if number in exact:
                    record, head, sha = exact[number]
                    env.update(CREDIT_EXPECT_HEAD=head.decode("ascii"), CREDIT_EXPECT_MERGE=sha.decode("ascii"))
                elif number in inputs:
                    pr, files = inputs[number]
                    (item_dir / "pr.json").write_text(json.dumps(pr))
                    (item_dir / "files.json").write_text(json.dumps(files))
                    env.update(MERGE_SHA=pr["merge_commit_sha"], CREDIT_PR=str(item_dir / "pr.json"),
                               CREDIT_FILES=str(item_dir / "files.json"))
                started = time.monotonic()
                journal.write(b"try " + record + b"\n")
                result = child_run(["bash", tool, number], deadline, cwd=item_dir, env=env,
                                   stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
                if result is None:
                    result = subprocess.CompletedProcess([], 124, stdout=b"")
                attempts += 1
                if result.returncode == 0 and payload.exists():
                    ident = str(attempts)
                    entries.append({"id": ident, "item": json.loads(payload.read_text())})
                    records_by_id[ident] = (record, number in exact)
                else:
                    kind = outcome(result, False, number in exact)
                    outcomes[kind] = outcomes.get(kind, 0) + 1
                    if result.returncode == 0 and number not in exact:
                        journal.write(b"done " + record + b"\n")
                    if extra:
                        return attempts
                if extra or time.monotonic() - last_flush >= 30:
                    confirmed = flush()
                    if extra and not confirmed:
                        return attempts
                if number in inputs:
                    time.sleep(max(0, 1 - (time.monotonic() - started)))
            flush()
    return attempts


def main():
    mode = sys.argv[1]
    if mode == "session":
        # session <seconds> <command...> (r10, tools/batch_pr.sh --sweep): run_session; its status
        sys.exit(run_session(float(sys.argv[2]), sys.argv[3:]))
    root = Path(os.environ["CREDIT_RETRY_FILE"]).parent
    waiting = pending(root)
    if mode == "snapshot":
        # snapshot [TRIES_OUT]: the records still waiting, in retry order, on stdout (the checkpoint's
        # credit_retry.txt, unchanged format), and their failed tries so far in TRIES_OUT for the next runner.
        if len(sys.argv) > 2:
            try:
                with open(sys.argv[2], "wb") as out:
                    out.writelines(b"%d %s\n" % (count, record) for record, count in waiting.items() if count)
            except OSError:
                pass  # the counts only order retries; the list itself below is what must be complete
        for number in waiting:
            print(number.decode("ascii"))
        return
    if mode != "retry":
        raise ValueError("expected snapshot or retry")
    # Only the retry worker writes this journal. The surrounding flock also
    # covers workers still finishing across an in-place dispatcher reload.
    retry(root, waiting)


if __name__ == "__main__":
    main()
