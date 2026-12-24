"""Checkpoint and retry merger credits, including exact grouped merge receipts."""
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager
import hashlib
import importlib.util
import json
import os
import re
from pathlib import Path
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
STARTED = time.monotonic()  # tools/merger_loop.sh ends a pass 300 s after it starts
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


def without_held(root, waiting):
    """waiting less the pull requests listed in .github/merger-credit-hold (one number a line): not sent now, and
    still in the list and in every checkpoint, since `snapshot` does not call this."""
    # Unlike the append-only journals, this checked-in list can end without a newline.
    try:
        with (root / "base/.github/merger-credit-hold").open("rb") as stream:
            held = {line.strip() for line in stream}
    except FileNotFoundError:
        return waiting
    return {record: tries for record, tries in waiting.items() if record.split(b" ")[0] not in held}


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


def as_replacement(number, row, files):
    """A proof that replaced a longer copy although it was filed as new: tools/credit.sh's marker, which needs the
    head, and the pull request built above has none."""
    marker = Path(os.environ.get("GITHUB_WORKSPACE") or "/nonexistent",
                  f"done/asreplace.{int(number)}.{row.get('headRefOid')}")
    if files[0]["status"] == "added" and files[0]["filename"].startswith("proofs/") and marker.exists():
        files[0]["status"] = "modified"


def batch_inputs(numbers, *, exact=None):
    repo = os.environ.get("REPO", "")
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo):
        return {}
    numbers = [n for n in numbers if re.fullmatch(rb"[1-9][0-9]{0,8}", n)]
    if not numbers:
        return {}
    fields = """number merged mergedAt createdAt baseRefName mergeCommit { oid } url
                author { __typename login } body changedFiles files(first:2) { totalCount nodes { path changeType } } headRefOid"""
    aliases = " ".join(f"p{int(n)}:pullRequest(number:{int(n)}){{{fields}}}" for n in numbers)
    query = ('query($owner:String!,$name:String!){ rateLimit{remaining} '
             'repository(owner:$owner,name:$name){ nameWithOwner ' + aliases + ' }}')
    owner, name = repo.split("/")
    payload = {"query": query, "variables": {"owner": owner, "name": name}}
    try:
        # Use the same exported gh wrapper and App budget as direct credit reads.
        output = subprocess.run(["bash", "-c", "gh api graphql --input -"], input=json.dumps(payload),
                                capture_output=True, text=True, timeout=15, check=True)
        response = json.loads(output.stdout)
        data = response["data"]
        result = data["repository"]
        if response.get("errors") or result["nameWithOwner"] != repo or data["rateLimit"]["remaining"] < 1000:
            return {}
        entries = {}
        for number in numbers:
            row = result.get(f"p{int(number)}")
            entry = merged_input(repo, number, row)
            if entry and (exact is None or (row.get("headRefOid"), entry[0]["merge_commit_sha"]) == exact.get(number)):
                as_replacement(number, row, entry[1])
                entries[number] = entry
        return entries
    except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.SubprocessError):
        return {}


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
    try:
        if os.environ.get("OMA_CREDIT_BATCH") == "1":
            retry_bulk(root, work, limit, exact, numbers, outcomes,
                       keep=DRAIN_KEEP if drain_named(root) else frozenset())
        else:
            attempt(root, work, limit, exact, numbers, outcomes)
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


def attempt(root, work, limit, exact, numbers, outcomes):
    confirmations = 0
    attempts = 0
    env = {**os.environ, "CREDIT_RETRY_FILE": os.devnull}
    with (root / "credit_attempts.log").open("ab", buffering=0) as journal:
        for offset in range(0, len(numbers), 10):
            chunk = numbers[offset:offset + 10]
            active_limit = batch_limit(root) if limit else 0
            if offset >= 30 and (offset >= active_limit or confirmations < 24):
                break
            inputs = batch_inputs([number for number in chunk if number not in exact]) if active_limit else {}
            for number in chunk:
                extra = attempts >= 30
                if extra and (number not in inputs or batch_limit(root) <= attempts):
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
                result = subprocess.run(["bash", root / "base/tools/credit.sh", number], cwd=work,
                                        env=call_env, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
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


def log_line(root, text):
    try:
        with (root / "merger_out.txt").open("a") as log:
            print(f"{time.strftime('%H:%M:%S', time.gmtime())} {text}", file=log)
    except OSError:
        pass


def log_refusal(root, record, reason, kept):
    """Every refusal with its number and reason: a credit that stops being retried is never dropped silently."""
    if isinstance(reason, dict):
        reason = json.dumps(reason, separators=(",", ":"))
    elif isinstance(reason, bytes):
        reason = reason.decode("utf-8", "replace")
    reason = re.sub(r"[^\x20-\x7e]+", " ", str(reason)).strip()[:300]
    log_line(root, f"credit refused #{record.split(b' ')[0].decode('ascii')} "
                   f"({'still owed' if kept else 'final'}): {reason or 'no reason given'}")


def retry_bulk(root, work, limit, exact, numbers, outcomes, keep=frozenset(), until=None):
    """Batch transport under the serial path's 30 / guarded-60 GitHub policy.

    Flush each baseline group before measuring success. Beyond 30, send one at a
    time so the first unconfirmed credit stops the pass, just like attempt().
    The drain sends its unusual pull requests through here: `keep` names refusals that stay owed, and no preparation
    starts after `until` (time.monotonic()).
    """
    tool = root / "base/tools/credit.sh"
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
            subprocess.run(["bash", tool, "--batch", source, output], cwd=directory,
                           env={**os.environ, "CREDIT_RETRY_FILE": os.devnull}, check=False)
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
                kept = state == "refused" and (is_exact or (answer.get("body") or {}).get("error") in keep)
                if state == "refused":
                    log_refusal(root, record, answer.get("body"), kept)
                if confirmed:
                    kind = "ok"
                elif state == "refused":
                    kind = "unconfirmed" if kept else "final"
                else:
                    body = answer.get("body")
                    kind = body.get("error", "no_answer") if isinstance(body, dict) else "no_answer"
                outcomes[kind] = outcomes.get(kind, 0) + 1
                if confirmed or (state == "refused" and not kept):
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
            inputs = batch_inputs([number for number in chunk if number not in exact]) if active_limit else {}
            for number in chunk:
                extra = attempts >= 30
                if extra and (number not in inputs or batch_limit(root) <= attempts):
                    return attempts
                if until is not None and time.monotonic() >= until:
                    break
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
                result = subprocess.run(["bash", tool, number], cwd=item_dir, env=env,
                                        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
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
                        log_refusal(root, record, result.stdout, False)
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


# --- Drain: `drain LIMIT EXPIRY` in .github/merger-credit-retries. A long list of owed credits is read in bulk over
# GraphQL and sent in chunks of credit_batch.MAX_ITEMS, inside the same 300 s pass. The payload, the ledger line and the
# journal are the ones of the serial way (tools/credit.sh); whatever is not a plain one-file merge goes that way.
# Credits are sent in ascending pull request number (up to DRAIN_CHUNKS neighbouring chunks overlap).
DRAIN_MAX = 2400           # records a pass may take
DRAIN_READ = 30            # pull requests, then merged files, in one GraphQL query each
DRAIN_CHUNKS = 4           # chunks on their way to the site at the same time (one until a first chunk went well)
DRAIN_BUDGET = 3000        # GitHub calls (REST) and points (GraphQL) that must be left
DRAIN_LAST_SEND = 240      # seconds into the pass: no chunk is sent later
DRAIN_LAST_SERIAL = 262    # seconds into the pass: no serial preparation starts later
DRAIN_END = 288            # seconds into the pass: every call to the site has ended
# The records this round of the drain asked about, one a line; "? RECORD" when no answer came for a reason of the site's
# or GitHub's: asked again in the same round, until it happened DRAIN_UNSURE times.
DRAIN_ASKED = "credit_drain_asked.txt"
DRAIN_UNSURE = 3
# Refusals another merge or a site update can lift: the drain keeps these credits owed.
DRAIN_KEEP = frozenset(("too_many_reductions", "unknown_problem"))
DRAIN_WAITS = "step_not_registered_yet"  # a normal answer: the reduction that defines the step has no credit yet
# The site is up and could not read GitHub for this item. Any other 5xx, or a 429, ends the pass.
DRAIN_GITHUB_SIDE = frozenset((DRAIN_WAITS, "step_check_unavailable", "github_unavailable"))
STEP_ID = re.compile(r"(.+\.R[0-9]{1,2})\.H[1-4]")
REDUCTION_ID = re.compile(r"(.+)\.R[0-9]{1,2}")


def drain_limit(root):
    try:
        control = (root / "base/.github/merger-credit-retries").read_text().split()
    except (OSError, UnicodeError):
        return 0
    if ((root / "budget_low").exists() or len(control) != 3 or control[0] != "drain"
            or not re.fullmatch(r"[1-9][0-9]{1,3}", control[1]) or not re.fullmatch(r"[1-9][0-9]{9}", control[2])
            or time.time() >= int(control[2])):
        return 0
    return min(DRAIN_MAX, int(control[1]))


def drain_named(root):
    """The control file names a drain, live or not (expired, budget low, malformed)."""
    try:
        return (root / "base/.github/merger-credit-retries").read_text().split()[:1] == ["drain"]
    except (OSError, UnicodeError):
        return False


def held_numbers(root):
    """The numbers of .github/merger-credit-hold, or None when the file is missing, empty or not one number a line."""
    try:
        held = (root / "base/.github/merger-credit-hold").read_bytes().split(b"\n")
    except OSError:
        return None
    if held[-1] == b"":
        held.pop()
    held = [line.strip() for line in held]
    return set(held) if held and all(re.fullmatch(rb"[1-9][0-9]{0,8}", n) for n in held) else None


def beside(name):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).resolve().with_name(name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


GH_SAID = [""]  # what gh said about its last call


def gh_json(args, payload=None):
    """gh's JSON answer, or None. gh exits 1 when GraphQL names an error next to its data: the caller reads both."""
    GH_SAID[0] = ""
    try:
        output = subprocess.run(["bash", "-c", 'gh api "$@"', "gh", *args], input=payload, capture_output=True, timeout=30)
        GH_SAID[0] = " ".join(output.stderr.decode("ascii", "replace").split())[:160]
        answer = json.loads(output.stdout)
        return answer if isinstance(answer, dict) and (output.returncode == 0 or "data" in answer) else None
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        GH_SAID[0] = GH_SAID[0] or type(error).__name__
        return None


def drain_budget():
    resources = (gh_json(["rate_limit"]) or {}).get("resources") or {}
    try:
        return min(resources[kind]["remaining"] for kind in ("core", "graphql")) >= DRAIN_BUDGET
    except (KeyError, TypeError):
        return False


class DrainStop(Exception):
    pass


def drain_query(head, body, variables, spent):
    owner, name = os.environ["REPO"].split("/")
    query = (f"query($owner:String!,$name:String!{head}){{ rateLimit{{cost remaining}} "
             f"repository(owner:$owner,name:$name){{ nameWithOwner {body} }}}}")
    answer = gh_json(["graphql", "--input", "-"],
                     json.dumps({"query": query, "variables": {"owner": owner, "name": name, **variables}}).encode())
    try:
        result, rate = answer["data"]["repository"], answer["data"]["rateLimit"]
        if (result["nameWithOwner"] != os.environ["REPO"]
                or any(error.get("type") != "NOT_FOUND" for error in answer.get("errors") or [])):
            raise DrainStop(f"GitHub answered GraphQL with an error: {GH_SAID[0]}")
        spent[0] += 1
        spent[1] += rate["cost"]
        if rate["remaining"] < DRAIN_BUDGET:
            raise DrainStop("GraphQL budget low")
        return result
    except (KeyError, TypeError, AttributeError):
        raise DrainStop(f"GitHub did not answer GraphQL: {GH_SAID[0]}") from None


def own_merge(number, row):
    """tools/credit.sh's default-mode check: the merge commit GitHub names is this pull request's own."""
    commit, head = row["mergeCommit"], row.get("headRefOid") or ""
    subject = (commit.get("message") or "").split("\n")[0]
    parents = commit.get("parents") or {}
    count, nodes = parents.get("totalCount"), [node["oid"] for node in parents.get("nodes") or []]
    numbered = subject.endswith(f" (#{int(number)})")
    return ((count == 1 and commit["oid"] != head and numbered)
            or (count == 2 and head != "" and nodes[1:2] == [head]
                and (numbered or subject.startswith(f"Merge pull request #{int(number)} from "))))


def drain_read(group, spent):
    """One group of records: {record: item}. An item is None for the serial way, "not_merged_yet" when GitHub says so
    (the serial way would only ask again), else (payload without its token, ledger's pull request)."""
    repo, numbers = os.environ["REPO"], [record.split(b" ")[0] for record in group]
    rows = drain_query("", " ".join(
        f"""p{int(n)}:pullRequest(number:{int(n)}){{ number merged mergedAt createdAt baseRefName headRefOid url body
        mergeCommit {{ oid message parents(first:2) {{ totalCount nodes {{ oid }} }} }} author {{ __typename login }}
        changedFiles files(first:2) {{ totalCount nodes {{ path changeType }} }} }}""" for n in numbers), {}, spent)
    items, wanted = {}, []
    for record, number in zip(group, numbers):
        row = rows.get(f"p{int(number)}")
        items[record] = None
        if isinstance(row, dict) and row.get("merged") is False:
            items[record] = "not_merged_yet"
        entry = merged_input(repo, number, row)
        if entry is None:
            continue
        pr, files = entry
        fields = receipt(record)
        if fields is not None:
            if [row.get("headRefOid"), pr["merge_commit_sha"]] != [f.decode("ascii") for f in fields[1:]]:
                continue
        elif not own_merge(number, row):
            continue
        as_replacement(number, row, files)
        wanted.append((record, pr, files))
    if not wanted:
        return items
    blobs = drain_query("".join(f",$e{i}:String!" for i in range(len(wanted))), " ".join(
        f"s{i}:object(expression:$e{i}){{ ... on Blob {{ oid text isBinary isTruncated }} }}" for i in range(len(wanted))),
        {f"e{i}": f"{pr['merge_commit_sha']}:{files[0]['filename']}" for i, (_, pr, files) in enumerate(wanted)}, spent)
    for i, (record, pr, files) in enumerate(wanted):
        blob = blobs.get(f"s{i}") or {}
        text, oid = blob.get("text"), blob.get("oid")
        if blob.get("isBinary") is not False or blob.get("isTruncated") is not False or not isinstance(text, str):
            continue
        try:
            data = text.encode("utf-8")
        except UnicodeError:
            continue
        if not data or hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() != oid:
            continue
        item = {"pr": pr["number"], "merged": True, "base": "main", "handle": pr["user"]["login"], "body": pr["body"],
                "mergeSha": pr["merge_commit_sha"], "url": pr["html_url"], "openedAt": pr["created_at"],
                "mergedAt": pr["merged_at"], "files": files}
        if files[0]["status"] == "added" and not files[0]["filename"].startswith("statements/"):
            item.update(source=text, sourceBlob=oid)
        items[record] = (item, pr, text)
    return items


def drain_needs(path):
    """What must be answered before this file's credit is sent: earlier credits of the same file, and the reduction
    that defines the step it is about."""
    folder, name = path[:-len(".lean")].split("/", 1)
    if folder == "reductions" and (match := REDUCTION_ID.fullmatch(name)):
        name = match.group(1)
    match = STEP_ID.fullmatch(name)
    return {path} | ({f"reductions/{match.group(1)}.lean"} if match else set())


def drain_marks(root):
    """The lines of DRAIN_ASKED; on a new runner, the ones the checkpoint carried in credit_tries.txt ("drain LINE":
    pending() ignores them there)."""
    if (root / DRAIN_ASKED).exists():
        return list(records(root / DRAIN_ASKED))
    return [line[len(b"drain "):] for line in records(root / TRIES) if line.startswith(b"drain ")]


def drain_order(root, waiting, limit):
    """At most `limit` records in ascending pull request number, whatever their failed tries: the lowest numbers not
    asked about in this round. When all were, a new round starts from the lowest."""
    marks = drain_marks(root)
    unsure = {}
    for line in marks:
        if line.startswith(b"? "):
            unsure[line[2:]] = unsure.get(line[2:], 0) + 1
    asked = {line for line in marks if not line.startswith(b"? ")}
    asked |= {record for record, times in unsure.items() if times >= DRAIN_UNSURE}
    left = [record for record in waiting if record not in asked]
    if not left:
        left, marks = list(waiting), []
    part = root / (DRAIN_ASKED + ".part")
    part.write_bytes(b"".join(line + b"\n" for line in marks))
    part.replace(root / DRAIN_ASKED)
    return sorted(left, key=lambda record: int(record.split(b" ")[0]))[:limit]


def drain(root, waiting):
    outcomes, spent = {}, [0, 0]
    owed = len(waiting)
    try:
        why = drain_pass(root, waiting, outcomes, spent)
    except Exception as error:  # the line below must say how the pass ended, whatever ended it
        why = f"{type(error).__name__}"
        raise
    finally:
        summary = " ".join(f"{k}={v}" for k, v in sorted(outcomes.items(), key=lambda kv: (-kv[1], kv[0])))
        log_line(root, f"credit drain pass: {owed} waiting, {sum(outcomes.values())} attempted in "
                       f"{time.monotonic() - STARTED:.0f}s, {spent[0]} GraphQL queries ({spent[1]} points): "
                       f"{summary or 'nothing'}; ended: {why}")


@contextmanager
def ledger_source(path):
    """LEDGER_SOURCE for ledger_entry.py, for as long as the drain's threads live. Never changed while they run: Python
    lets its other threads go on while one starts a child, and a change of the environment at that moment makes the
    child's exec fail ("Bad address"): the chunk is then unconfirmed and the pass ends."""
    os.environ["LEDGER_SOURCE"] = str(path)
    try:
        yield
    finally:
        del os.environ["LEDGER_SOURCE"]


def drain_pass(root, waiting, outcomes, spent):
    held = held_numbers(root)
    if held is None:
        return "refused to run: .github/merger-credit-hold is missing, empty or malformed"
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", os.environ.get("REPO", "")):
        return "no REPO"
    if not drain_budget():
        return f"GitHub budget under {DRAIN_BUDGET} or unknown"
    if not os.environ.get("OMA_SITE"):
        os.environ.pop("OMA_SITE", None)  # an unset repository variable arrives empty: credit_batch's default host
    credit_batch, ledger_entry = beside("credit_batch"), beside("ledger_entry")
    credit_batch.DEADLINE = STARTED + DRAIN_END
    waiting = {r: tries for r, tries in waiting.items() if r.split(b" ")[0] not in held}
    order = drain_order(root, waiting, drain_limit(root))
    groups = deque(order[i:i + DRAIN_READ] for i in range(0, len(order), DRAIN_READ))
    work = root / "credit_retry_work"
    work.mkdir(exist_ok=True)
    ready, serial, sending, failed = deque(), [], {}, set()
    reading = why = None
    parallel = 1

    def count(kind):
        outcomes[kind] = outcomes.get(kind, 0) + 1

    def asked(record, sure=True):
        marks.write((b"" if sure else b"? ") + record + b"\n")

    def alone(_):
        raise OSError("the drain sends no single calls")  # the site's batch switch is off: stays owed, ends the pass

    def send(chunk):
        return credit_batch.submit([{"id": str(i), "item": item} for i, (_, item, _, _) in enumerate(chunk)], single=alone)

    def next_chunk():
        """In order; an item waits while what it needs is on its way, in this chunk or still before it."""
        chunk, later = [], deque()
        ahead = {entry[1]["files"][0]["filename"] for sent in sending.values() for entry in sent}
        while ready and len(chunk) < credit_batch.MAX_ITEMS:
            entry = ready.popleft()
            path, needs = entry[1]["files"][0]["filename"], drain_needs(entry[1]["files"][0]["filename"])
            if needs & failed:
                failed.add(path)   # what it needs is still owed: not sent in this round
                asked(entry[0])
                count("waits_for_parent")
            elif needs & ahead:
                later.append(entry)
            else:
                chunk.append(entry)
            ahead.add(path)
        later.extend(ready)
        ready.clear()
        ready.extend(later)
        return chunk

    def ledger(pr, files, text, directory):
        # tools/credit.sh writes this line before the credit is sent; without it the credit is not sent.
        if not os.environ.get("LEDGER_FILE"):
            return True
        source, pr_file, files_file = (directory / name for name in ("source", "pr.json", "files.json"))
        source.write_bytes(text.encode("utf-8"))
        pr_file.write_text(json.dumps(pr))
        files_file.write_text(json.dumps(files))
        argv, sys.argv = sys.argv, ["ledger_entry.py", str(pr_file), str(files_file)]
        try:
            return not ledger_entry.main()
        except Exception:
            return False
        finally:
            sys.argv = argv

    def settle(chunk, answers):
        """Journal one chunk's answers. Returns why the pass must end, or None."""
        answers = {answer["id"]: answer for answer in answers}
        site_side = set()
        stop, confirmed, expected, refused = None, 0, 0, 0
        states = []
        for i, (record, item, _, _) in enumerate(chunk):
            answer = answers.get(str(i), {})
            body = answer.get("body") if isinstance(answer.get("body"), dict) else {}
            state, error, status = answer.get("state", "owed"), body.get("error"), answer.get("status", 503)
            confirmed += state == "ok"
            expected += state != "ok" and (error == DRAIN_WAITS or error in DRAIN_KEEP)
            refused += state == "refused" and error not in DRAIN_KEEP
            if state == "owed" and (status == 429 or status >= 500) and error not in DRAIN_GITHUB_SIDE:
                stop = f"the site answered {status} {error or ''}".rstrip()
                site_side.add(record)
            states.append((record, item, state, error, body))
        healthy = 2 * (len(chunk) - confirmed - expected) <= len(chunk)
        # A refusal is final only while the site confirms at least twice as many credits in this pass: a fault of ours
        # or of the site drops nothing.
        trusted = healthy and outcomes.get("ok", 0) + confirmed >= 2 * (outcomes.get("final", 0) + refused)
        for record, item, state, error, body in states:
            asked(record, sure=record not in site_side and healthy)
            if state == "ok":
                journal.write(b"done " + record + b"\n")
                count("ok")
                continue
            failed.add(item["files"][0]["filename"])
            if state == "refused":
                kept = error in DRAIN_KEEP or receipt(record) is not None or not trusted
                log_refusal(root, record, body, kept)
                if not kept:
                    journal.write(b"done " + record + b"\n")
                count(f"{error}_kept" if kept else "final")
            else:
                count(error or "no_answer")
        return stop or (None if healthy else "over half of a chunk not confirmed")

    cwd = os.getcwd()
    with tempfile.TemporaryDirectory(prefix="drain-", dir=work) as temp, \
            ledger_source(Path(temp) / "source"), \
            (root / "credit_attempts.log").open("ab", buffering=0) as journal, \
            (root / DRAIN_ASKED).open("ab", buffering=0) as marks, \
            ThreadPoolExecutor(DRAIN_CHUNKS + 1) as pool:
        os.chdir(temp)  # ledger_entry.py looks for base/<path> here first: the merged bytes stand, not main's copy
        try:
            while True:
                if why is None:
                    if not drain_limit(root):
                        why = "switched off, expired or budget low"
                    elif held_numbers(root) is None:
                        why = "the hold list is gone"
                    elif time.monotonic() - STARTED >= DRAIN_LAST_SEND:
                        why = "time"
                if why is None and reading is None and groups and len(ready) < DRAIN_CHUNKS * credit_batch.MAX_ITEMS:
                    group = groups.popleft()
                    reading = (group, pool.submit(drain_read, group, spent))
                if reading is not None and reading[1].done():
                    group, future = reading
                    reading = None
                    try:
                        items = future.result()
                    except Exception as error:
                        why = why or (str(error) if isinstance(error, DrainStop) else f"read: {type(error).__name__}")
                        items = {}
                        for record in group:
                            asked(record, sure=False)
                    if why is None:
                        for record, item in items.items():
                            if isinstance(item, tuple):
                                ready.append((record, *item))
                                continue
                            asked(record, sure=item is not None)
                            if item is None:
                                serial.append(record)
                            else:
                                count(item)
                while why is None and len(sending) < parallel and ready:
                    if len(ready) < credit_batch.MAX_ITEMS and (reading is not None or groups):
                        break
                    now_held, chunk = held_numbers(root), next_chunk()
                    if now_held is None:
                        why = "the hold list is gone"
                        break
                    prepared = []
                    for entry in chunk:
                        record, item, pr, text = entry
                        if record.split(b" ")[0] in now_held:
                            continue
                        journal.write(b"try " + record + b"\n")
                        if ledger(pr, item["files"], text, Path(temp)):
                            prepared.append(entry)
                        else:
                            failed.add(item["files"][0]["filename"])
                            asked(record, sure=False)
                            count("no_ledger_line")
                    if not prepared:
                        break
                    sending[pool.submit(send, prepared)] = prepared
                finished = [future for future in sending if future.done()]
                for future in finished:
                    stop = settle(sending.pop(future), [] if future.exception() else future.result())
                    why = why or stop
                    parallel = DRAIN_CHUNKS if why is None else parallel
                if finished or (why is None and reading is None and groups
                                and len(ready) < DRAIN_CHUNKS * credit_batch.MAX_ITEMS):
                    continue  # the next read starts now, not when a chunk has been answered
                pending_work = [*sending, *([reading[1]] if reading else [])]
                if pending_work:
                    wait(pending_work, timeout=5, return_when=FIRST_COMPLETED)
                elif why is not None or not (ready or groups):
                    break
        finally:
            os.chdir(cwd)
    if serial and why in (None, "time"):
        now_held = held_numbers(root)  # the list may have changed since these were read
        if now_held is None:
            return "the hold list is gone"
        serial = [record for record in serial if record.split(b" ")[0] not in now_held]
    if serial and why in (None, "time") and drain_budget():
        exact = {}
        for record in serial:
            if (fields := receipt(record)) is not None:
                exact[fields[0]] = (record, *fields[1:])
        attempts = retry_bulk(root, work, 0, exact, [r.split(b" ")[0] for r in serial][:30], outcomes,
                              keep=DRAIN_KEEP, until=STARTED + DRAIN_LAST_SERIAL)
        with (root / DRAIN_ASKED).open("ab") as marks:
            marks.writelines(record + b"\n" for record in serial[:attempts])
    return why or "end of the list"


def main():
    mode = sys.argv[1]
    root = Path(os.environ["CREDIT_RETRY_FILE"]).parent
    waiting = pending(root)
    if mode == "snapshot":
        # snapshot [TRIES_OUT]: the records still waiting, in retry order, on stdout (the checkpoint's
        # credit_retry.txt, unchanged format), and their failed tries so far in TRIES_OUT for the next runner.
        if len(sys.argv) > 2:
            try:
                with open(sys.argv[2], "wb") as out:
                    out.writelines(b"%d %s\n" % (count, record) for record, count in waiting.items() if count)
                    out.writelines(b"drain " + line + b"\n" for line in drain_marks(root)
                                   if line.removeprefix(b"? ") in waiting)
            except OSError:
                pass  # the counts only order retries; the list itself below is what must be complete
        for number in waiting:
            print(number.decode("ascii"))
        return
    if mode != "retry":
        raise ValueError("expected snapshot or retry")
    # Only the retry worker writes this journal. The surrounding flock also
    # covers workers still finishing across an in-place dispatcher reload.
    if os.environ.get("OMA_CREDIT_BATCH") == "1" and drain_limit(root):
        drain(root, waiting)
    elif drain_named(root) and held_numbers(root) is None:
        log_line(root, "credit retry pass: refused to run: .github/merger-credit-hold is missing, empty or malformed")
    else:
        retry(root, without_held(root, waiting))


if __name__ == "__main__":
    main()
