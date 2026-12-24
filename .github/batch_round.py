#!/usr/bin/env python3
"""The pull requests one batch-check run checks, read from Git once for all of its jobs.

Run by the census job of .github/workflows/batch-check.yml, after tools/batch_census.sh, in the run's only checkout.
Before, each of 64 jobs checked out this repository, listed its pull requests and downloaded the merge commits of
about 20,000 of them, to check nine: some 5,000 Git reads a run. GitHub recommends at most 15 read operations a second
per repository, whoever makes them (docs.github.com, "Repository limits"), and answers 429 above its limit. Now this
job makes about five Git reads, one after the other, and the jobs make none: main, the merge commits of the round and
the merged files their checks need reach them as the artifact bsource.

  .github/batch-check-round      pull requests to check per hour: the first number in the file (0: none)
  .github/batch-check-first.tsv  pull requests to check first: number and head
  .github/batch-check-heavy.tsv  pull requests set aside, their check ran out of memory: number and head
  .github/batch-check-large.tsv  pull requests set aside, large and to be checked alone: number and head

Order: the listed ones as listed, then data/verification_priority.txt, then every open one with no verdict, oldest
first (what tools/batch_census.sh lists in recheck.tsv counts as without one). A bounded scan leaves its next one in
round-next: the following round goes on from that place in the order, also when that one is gone. One the merger has
already answered is never taken. One that a round took without giving its verdict (a job died, a fault) is taken again: three times, then
once a day, and the run's summary names those waiting for that. One whose check ran out of memory (memory.tsv in the
census), or that batch-check-heavy.tsv or batch-check-large.tsv lists, is set aside for a week with no word to its author:
it stays open, and another head of it is taken as any other. After the week a round takes it again, one in RETRIES of its
places at most, the one that has waited longest first. deferred.tsv says why each one waits, how often it was tried and
when its next turn comes. One not tried yet whose file has more than LINES lines is set aside too, before any check: the
round counts them in the files it has just read, and adds it to memory.tsv as run out of memory 0 times. A problem that
tools/large_proofs.txt lists is not concerned. One pull request never stops a round: one that cannot
be prepared, whose file is larger than the checker's per-problem limit (tools/large_proofs.txt; its size is asked first,
one API call each) or
whose checks would read too many merged files (OWN) is left out of it, and that counts as a try.
One that a job had no time left to check alone (alone.tsv in the census) comes before all others in the next round: the
first turn of a job, alone at once, and fewer others for that job. It keeps that place until a round takes it.
A read that GitHub refuses is asked again, for 12 minutes in all (the contents of files, refused twice, are asked of the
REST API, each checked by its Git id); refused to the end, the round is what the fetches before gave, and the next one goes
on from there; with nothing yet, the census job fails, no other job starts, and no pull request gets a verdict, a fault or a
try counted.

Reads  $OUT (the census), the checkout it runs in.  Writes  $OUT/round.tsv (job, number, head, merge commit, file,
"alone" for one to check alone),
$OUT/tried.tsv (number, head, times taken, when), $OUT/deferred.tsv (number, head, why it is not in this round and, for one
that waits, times tried and when its turn comes), $OUT/round-at, $OUT/recheck.tsv (rows added: tools/batch_verdicts.sh
then gives the new verdict an id of its own), $SOURCE/source.tar, and count, shards, commit, sha256 to GITHUB_OUTPUT.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import time
from urllib.parse import quote

SHARDS = 32         # jobs at most (tools/batch_check_yml.py SHARDS)
MOST = 480          # pull requests in one round at most, whatever the control file says
BACKFILL = 8        # merge-commit fetches per round at most, including listing retries (24 Dec: with 3, a stretch of old
                    # pull requests with stale merge commits left a round of 240 with 87)
SCREEN = 2000       # candidates whose merge commits are first read alone, in one read (none in a list of 500 or fewer)
NAMED = 1000        # those left out that the run's page names: it takes 1 MB; deferred.tsv has them all
PENDING = 6 * 3600  # an unreported answer reserves its path for at most the census recovery window
TIMES = 3           # rounds that may take a pull request without a verdict before it is taken once a day only
DAY = 86400
WEEK = 7 * DAY      # how long one stays set aside after its last try
LINES = 2000        # of the 111 files with more that reached Lean on a runner by 23 Dec, 110 ran out of memory
RETRIES = 30        # then one place in so many of a round, and one at least, goes to those whose week is over
OWN = 500           # merged files the checks of one pull request may read
ALL = 3000          # and those of one round: above it, the pull request that asks for the most is left out
ROUND_BYTES = 80_000_000   # and those of one round together: above it, the largest is left out
ALONE = 6           # pull requests that one check alone counts for when a round is shared out: up to 30 of a job's 45 minutes
ASK = 6             # REST API calls at once
SPARE = 6000        # calls that the REST API must have left this hour before the contents of files are asked of it
OTHER_HEAD = "its merge commit is of another head"
STALE = "checker inputs differ between the census snapshot and current main"   # (the next round reads the new main)
PATIENCE = 720      # seconds this script may spend in pauses and in reads that timed out, in all
CATALOGUE = "data/catalog.json"
HEAVY, LARGE = (Path(__file__).resolve().parent / f"batch-check-{name}.tsv" for name in ("heavy", "large"))
CHECK_TOOLS = {"tools/lint.py", "tools/prooflen.py", "tools/proof_checkout.py", "tools/check.sh",
               "tools/large_proofs.txt"}
LEAN_CHECK_TOOLS = {"oma_stage.lean", "oma_guard.lean", "oma_audit.lean"}
FILE = re.compile(r"(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean")
REFUSED = re.compile(r"returned error: (429|5\d\d)|HTTP (429|5\d\d)|Too Many Requests|rate limit|unable to access|"
                     r"RPC failed|\bEOF\b|hung up|unexpected disconnect|connecti(on|ng)|dial tcp|handshake|timed out", re.I)
waited = reads = refused = 0
# What GitHub refused, for the count of 429 answers (batch-check.yml)
MET = open(os.path.join(os.environ["RUNNER_TEMP"], "met429") if os.environ.get("RUNNER_TEMP") else os.devnull, "ab", 0)
summary = []        # lines for the run's page
waiting = {}        # {(number, head): (why, times tried, when its turn comes)} of those that wait
aside = set()       # the numbers of those set aside
again = []          # those of them whose turn it is in this round, (number, head)
places = {}         # {(number, head): its place in the order} of the others that a round may take
alone = set()       # those of `again` that a job starts with, alone
long = {}           # {(number, head): lines} of those this round found too long


class Failed(Exception):
    pass


class Refused(Failed):
    """GitHub answered none of the tries."""


def log(text):
    print(f"round: {text}", flush=True)


def local(*args, **more):
    """A Git command that never asks GitHub for a missing object. (A file name need not be UTF-8.)"""
    return subprocess.run(["git", "--no-lazy-fetch", *args], stdout=subprocess.PIPE, encoding="utf-8",
                          errors="surrogateescape", check=True, **more).stdout


def remote(*args, lines=(), program="git", tries=None, limit=300):
    """One Git read (or API call: gh), asked again with growing pauses and jitter while GitHub refuses it (`tries` at most),
    each try given up after `limit` seconds."""
    global waited, reads, refused
    pause = 15
    while True:
        reads += program == "git"
        try:
            done = subprocess.run([program, *args], input="".join(f"{line}\n" for line in lines), stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, encoding="utf-8", errors="replace", timeout=limit)
            if done.returncode == 0:
                return done.stdout
            error = done.stderr.strip()[-300:]
            MET.write(done.stderr.encode())
        except subprocess.TimeoutExpired:
            error = "timed out"
            waited += limit
        if not REFUSED.search(error):
            raise Failed(error)
        refused += 1
        if tries is not None and (tries := tries - 1) <= 0:
            raise Refused(error)
        wait = pause + random.uniform(0, pause / 2)
        if waited + wait > PATIENCE:
            raise Refused(f"GitHub refused this read for {waited / 60:.0f} min: {error}")
        log(f"refused ({error.splitlines()[-1][-120:]}), asked again in {wait:.0f} s")
        time.sleep(wait)
        waited, pause = waited + wait, min(240, pause * 2)


def table(path):
    """The rows of a file, split on white space; none when it is not there. `#` starts a comment."""
    try:
        with open(path, encoding="utf-8") as rows:
            return [row.split() for row in rows if row.strip() and not row.startswith("#")]
    except FileNotFoundError:
        return []


def heads(path):
    return {(r[0], r[1]): r[2:] for r in table(path)
            if len(r) > 1 and re.fullmatch(r"[1-9]\d*", r[0]) and re.fullmatch(r"[0-9a-f]{40}", r[1])}


def complete_census(out):
    """Only explicit successful reads can authorize a round or a replacement bcensus."""
    for name in ("prev-ok", "artifacts-ok", "checkpoint-ok", "rejections-ok"):
        if not (out / name).is_file() or (out / name).read_text().strip() != "ok":
            raise Failed(f"incomplete census: missing {name}")
    if (out / "rejection-gaps.tsv").exists() or (out / "rej-partial.tsv").exists():
        raise Failed("incomplete census: rejection history has gaps")
    # Empty tables are legitimate, but a missing, truncated or malformed table is not.
    for name, pattern in {
        "reviewed.tsv": r"[1-9]\d*\t[0-9a-f]{40}\n",
        "done.tsv": r"[1-9]\d*\t[0-9a-f]{40}\t\d+(?:\t[^\t\n]*)?\n",
        "tried.tsv": r"[1-9]\d*\t[0-9a-f]{40}\t\d+\t\d+\n",
        "recheck.tsv": r"[1-9]\d*\t[0-9a-f]{40}\t\d+\n",
        "green-queue.tsv": r"(?:\d+|[1-9]\d*\t[0-9a-f]{40})\n",
        "rej.tsv": r"[1-9]\d*\t[0-9a-f]{40}\t[^\t\n]*(?:\tgreen)?\n",
        "memory.tsv": r"[1-9]\d*\t[0-9a-f]{40}\t\d+\t\d+\n",
        "round-at": r"\d+\n",
        "round-next": r"[1-9]\d*\n",
        "alone.tsv": r"[1-9]\d*\t[0-9a-f]{40}\t\d+\n",
    }.items():
        if name in ("round-next", "alone.tsv") and not (out / name).exists():
            continue  # optional: until a bounded scan leaves candidates for the next round, a job one to check alone
        try:
            rows = (out / name).read_text().splitlines(keepends=True)
        except OSError as error:
            raise Failed(f"incomplete census: {name}") from error
        if any(not re.fullmatch(pattern, row) for row in rows) or (name in ("round-at", "round-next") and len(rows) != 1):
            raise Failed(f"incomplete census: malformed {name}")


def size(per_hour, last, now):
    """The round's share of the hour since the last one, so that the rate holds however often the workflow starts."""
    return min(MOST, int(per_hour * min(3600, max(0, now - last)) / 3600))


def choose(out, open_heads, first, hints, hold, now, count=0):
    """Every pull request a round of `count` may take, in order: [(number, head)]. Those in `again` come first."""
    done, reviewed, queued, recheck, tried = (heads(out / name) for name in (
        "done.tsv", "reviewed.tsv", "green-queue.tsv", "recheck.tsv", "tried.tsv"))
    rejected = heads(out / "rej.tsv")
    # times each ran out of memory (0: only too long to be tried with the others), since when it waits
    handed = {key: int(row[0]) for key, row in heads(out / "alone.tsv").items()
              if int(row[0]) >= int((tried.get(key) or (0, 0))[1])}     # (not taken again since)
    kept = {key: (int(row[0]), int(row[1])) for path in (LARGE, HEAVY, out / "memory.tsv") for key, row in heads(path).items()}
    retry_first, retry_blocked = {}, set()
    if (Path(__file__).resolve().parent / "merger-retry").is_file():
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
        from merger_retry import batch_candidates
        retry_first, retry_blocked = batch_candidates(out, Path(__file__).resolve().parents[1], now, open_heads)
        first = {**first, **retry_first}
    found, given_up, heavy, large, due, first_turn = [], [], [], [], [], []
    waiting.clear()
    for key in open_heads:
        if key in retry_blocked or key in reviewed or key in queued or f"|{key[0]}@{key[1]}|" in hold:
            continue
        if key in retry_first and key in kept and kept[key][0] > 0:
            continue  # no larger runner route: memory stays held indefinitely
        if key in kept:
            times, last = map(int, tried.get(key) or (0, 0))
            if key in done and int(done[key][0]) >= last and done[key][1:] != ["fault"] and key not in recheck:
                continue        # (answered: the merger's turn)
            if key in handed:
                first_turn.append((handed[key], int(key[0]), key))
                continue
            ran, since = kept[key]
            (heavy if ran else large).append(key[0])
            waiting[key] = ("its check ran out of memory" if ran else "large, to check alone",
                            max(ran, times), max(since, last) + WEEK)
            if waiting[key][2] <= now:
                due.append((waiting[key][2], int(key[0]), key))
            continue
        times, last = map(int, tried.get(key) or (0, 0))
        when, mark = 0, None
        if key in done:
            when, mark = int(done[key][0]), "".join(done[key][1:])
        if times:
            if when >= last and mark != "fault" and key not in recheck:
                continue
            if key in handed:
                first_turn.append((handed[key], int(key[0]), key))
                continue
            if times >= TIMES and key not in retry_first and now - last < DAY:
                given_up.append(key[0])
                waiting[key] = "taken with no verdict", times, last + DAY
                continue
        elif key in first:
            # Listed because its only verdict is a fault of ours, which the census can hold as a rejection.
            if mark not in (None, "fault") and key not in recheck:
                continue
        elif key not in recheck and (mark is not None or key in rejected):
            continue
        found.append((0 if key in first else 1 if key in hints else 2, times, first.get(key, 0), int(key[0]), key))
    aside.clear()
    aside.update(heavy, large, (key[0] for *_, key in first_turn))
    summary[:] = [f"{len(numbers)} pull requests {why}: " + " ".join(f"#{number}" for number in numbers)
                  for numbers, why in ((given_up, f"taken {TIMES} times or more with no verdict, tried once a day only"),
                                       (heavy, "wait for a checker with more memory"),
                                       (large, "large, to check alone")) if numbers]
    for line in summary:
        log(line[:400])
    stale = [key for key in first if key not in open_heads]
    log(f"{len(first)} listed first: {len(stale)} closed, in conflict or changed since, "
        f"{sum(key in reviewed for key in first)} answered by the merger, {sum(row[0] == 0 for row in found)} to check")
    log(f"{len(open_heads)} open and mergeable, {len(found)} to check")
    if count == 1 and max(tried, key=lambda key: int(tried[key][1]), default=None) in kept:
        due.clear()     # (a round of one place takes one of them every other time, else no other would have a turn)
    again[:] = [row[-1] for row in sorted(due)[:max(1, count // RETRIES)]]
    # One each job at most, so that each starts at once; in a round of a few places, only when none of the others is due.
    room = min(SHARDS, count // 4) if count > 3 else int(not again)
    first_turn.sort()
    waiting.update({key: ("to check alone, first in a round", int((tried.get(key) or [0])[0]), now) for *_, key in first_turn})
    alone.clear()
    alone.update(row[-1] for row in first_turn[:room])
    again[:0] = [row[-1] for row in first_turn[:room]]
    if first_turn:
        log(f"{len(first_turn)} handed on by a job to be checked alone, {len(alone)} of them in this round")
    places.clear()
    places.update((row[-1], row[:-1]) for row in sorted(found))
    return again + [*places]


def resumed(candidates, number, first, hints, tried):
    """`candidates` from the place of pull request `number` on, then those before it. It may have been answered, closed,
    changed or set aside since: its place in the list, not its number, says which ones come after it."""
    listed = {key[0]: key for key in first}
    if number in listed:
        key = listed[number]
        place = 0, int((tried.get(key) or [0])[0]), first[key], int(number)
    elif found := [places[key] for key in candidates if key[0] == number]:
        place = found[0]
    elif number in aside or any(places[key][:2] == (0, 0) for key in candidates):
        return candidates       # (its row may have left the list, which is not done: from the top)
    else:
        place = (1 if any(key[0] == number for key in hints) else 2,
                 min((int(value[0]) for key, value in tried.items() if key[0] == number), default=0), 0, int(number))
    start = next((index for index, key in enumerate(candidates) if places[key] >= place), 0)
    return candidates[start:] + candidates[:start]


def tree(commit, names):
    """{path: blob id} of those of `names` that `commit` has."""
    rows = local("--literal-pathspecs", "ls-tree", "-z", commit, "--", *names).split("\0")[:-1] if names else []
    return {row.split("\t", 1)[1]: row.split()[2] for row in rows if row.split()[1] == "blob"}


def absent(ids):
    rows = local("cat-file", "--batch-check=%(objectname)", input="".join(f"{i}\n" for i in sorted(ids))).splitlines()
    return {row.split()[0] for row in rows if row.endswith(" missing")}


def at_once(ask, items):
    """[ask(*item)], ASK calls at a time, one try each. After the first that gives no answer no other is made: they are
    None, and the caller asks for them in its own patient way."""
    stopped = []

    def one(item):
        try:
            answer = None if stopped else ask(*item)
        except (OSError, subprocess.SubprocessError):
            answer = None
        if answer is None:
            stopped.append(item)
        return answer
    with ThreadPoolExecutor(ASK) as pool:
        return list(pool.map(one, items))


def described(name, merge, _blob=None):
    return ("api", f"repos/{os.environ['GITHUB_REPOSITORY']}/contents/{quote(name)}?ref={merge}",
            "--jq", "[.size, .sha] | @tsv")


def description(*item):
    done = subprocess.run(["gh", *described(*item)], stdout=subprocess.PIPE, stderr=MET, text=True, timeout=60)
    return done.stdout if done.returncode == 0 else None


def size_of(name, merge, blob, answer=None):
    """The size of a pull request's file, from GitHub's description of it: nothing is downloaded with Git before this."""
    size, found = (answer or remote(*described(name, merge), program="gh")).split()
    if found != blob:
        raise ValueError("GitHub describes another file under this name (a link?)")
    return int(size)


def file_limit(name):
    """The same proof-only exceptions and bounds as tools/lint.py."""
    cap = 512
    if name.startswith("proofs/"):
        problem = name[len("proofs/"):-len(".lean")]
        for row in table(Path(__file__).resolve().parents[1] / "tools/large_proofs.txt"):
            row = " ".join(row).split("#", 1)[0].split()
            if len(row) == 2 and row[0] == problem and row[1].isdigit():
                cap = max(cap, min(int(row[1]), 4096))
    return cap * 1024


def content(blob):
    """One file's contents from the REST API into the repository, if they give this very id."""
    done = subprocess.run(["gh", "api", "-H", "Accept: application/vnd.github.raw+json",
                           f"repos/{os.environ['GITHUB_REPOSITORY']}/git/blobs/{blob}"],
                          stdout=subprocess.PIPE, stderr=MET, timeout=60)
    if done.returncode or hashlib.sha1(b"blob %d\0" % len(done.stdout) + done.stdout).hexdigest() != blob:
        return None
    subprocess.run(["git", "hash-object", "-w", "--stdin"], input=done.stdout, stdout=subprocess.DEVNULL, check=True)
    return blob


def fetch_contents(lost):
    """These blobs, all with one Git read; when GitHub refuses it twice, from the REST API (its own hourly limit, which the
    whole repository shares: only when plenty is left), and what that does not give with Git again."""
    def ask(ids, **more):
        remote("-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q", "--no-tags", "--no-write-fetch-head",
               "--recurse-submodules=no", "--filter=blob:none", "--stdin", "origin", lines=sorted(ids), **more)
    try:
        return ask(lost, tries=2)
    except Refused:
        try:
            spare = int(subprocess.run(["gh", "api", "rate_limit", "--jq", ".resources.core.remaining"], text=True,
                                       stdout=subprocess.PIPE, stderr=MET, check=True, timeout=60).stdout)
        except (OSError, ValueError, subprocess.SubprocessError):
            spare = 0
        if spare >= SPARE + len(lost):
            at_once(content, [(blob,) for blob in sorted(lost)])
            left = absent(lost)
            log(f"GitHub refused the Git read of {len(lost)} files: {len(lost) - len(left)} came from the REST API")
            lost = left
    if lost:
        ask(lost)


def main_changes(current_main):
    """Changed blobs between the census checkout and the current main read with the PR refs, once per observed main.

    Raw, recursive, rename-free output includes additions, removals and same-name replacements; comparing
    inventories of path names would miss a shorter proof replacing the old blob. No blobs are fetched here.
    """
    rows = local("diff-tree", "-r", "--raw", "--no-renames", "--no-abbrev", "-z",
                 f"HEAD..{current_main}").split("\0")[:-1]
    changed = set()
    for header, name in zip(rows[::2], rows[1::2]):
        before_mode, after_mode, before_blob, after_blob, _ = header.split()
        if before_blob != after_blob or before_mode[1:] != after_mode:
            changed.add(name)
    return changed


def module_paths(names):
    # tools/check.sh copy_library: two old names can give the same module; both are read then.
    modules = {}
    for name in names:
        if name.startswith(("statements/", "reductions/")) and name.endswith(".lean"):
            plain = re.sub(r"[^A-Za-z0-9]", "_", name.split("/", 1)[1][:-5])
            modules.setdefault(("S_" if name[0] == "s" else "R_") + plain, []).append(name)
    return modules


def files(taken, merges, seen, unreported, module, changed, used_before=(), bytes_before=0):
    """({key: its file, or "-" when the merge changes something else}, the merged files their checks read, {key: why it
    is left out of this round}), all fetched.

    main has 92,000 statements and reductions. GitHub refuses a read of them all far more often than a short one (22 Dec:
    seven times in a row), and a check reads a few: those the linter wants (tools/proof_checkout.py) and every module
    of theirs that a file names, directly or not. A module main does not have stays missing, as in a full checkout."""
    from proof_checkout import lint_prerequisites
    path, needs, used, sizes, parents, left, dependencies, own_blob, asked_size = ({} for _ in range(9))
    changed_modules = module_paths(changed)
    budget_full = False

    def leave(key, why):
        left[key] = why
        for part in (path, needs, used, sizes, dependencies):
            part.pop(key, None)
        log(f"#{key[0]}: {why}, left out of this round")

    for row in local("log", "--no-walk=unsorted", "--format=%H %P", *(merges[key] for key in taken)).splitlines():
        commit, *parents[commit] = row.split()
    seen = set(seen)
    for key in taken:
        merge = merges[key]
        if len(parents[merge]) != 2 or parents[merge][1] != key[1]:
            leave(key, OTHER_HEAD)
            continue
        try:
            change = local("diff-tree", "-r", "--no-renames", "--name-status", "-z", parents[merge][0], merge)
            change = change.split("\0")[:-1]
            if not any(name.startswith(("proofs/", "statements/", "reductions/")) for name in change[1::2]):
                if key in again:    # (a try like any other, else it would stay the first in line for ever)
                    leave(key, "its merge changes no proof, statement or reduction")
                continue
            if any(name.startswith("data/") or name in CHECK_TOOLS or name.rsplit("/", 1)[-1] in LEAN_CHECK_TOOLS
                   for name in changed):
                leave(key, STALE)
                continue
            dependencies[key] = set(change[1::2])  # includes statements, even though --base-paths emits none for them
            for name in change[1::2]:
                if FILE.fullmatch(name):
                    dependencies[key].update(lint_prerequisites(name))
                    asked = subprocess.run([sys.executable, "-IB", "tools/lint.py", "--base-paths", name],
                                           stdout=subprocess.PIPE, text=True, check=True).stdout
                    dependencies[key].update(asked.splitlines())
            if changed & dependencies[key]:
                leave(key, STALE)
                continue
            path[key], needs[key], used[key] = "-", set(), {}
            if len(change) == 2 and change[0] in "AM" and FILE.fullmatch(change[1]):
                name = path[key] = change[1]
                if name in seen or unreported.get(name, int(key[0])) < int(key[0]):
                    for part in (path, needs, used, dependencies):
                        part.pop(key, None)
                    log(f"#{key[0]}: {name} has an earlier pending filing or is already in this round")
                    if key in again:
                        left[key] = "its file has an earlier pending filing or is already in this round"
                    continue
                seen.add(name)
                root = name.split("/", 1)[1].split(".", 1)[0]
                wanted = [*lint_prerequisites(name), CATALOGUE]   # what the linter knows a problem by
                known = tree("HEAD", wanted)
                used[key] = {name: blob for name, blob in known.items() if name.startswith(("statements/", "reductions/"))}
                on_main = tree("HEAD", [name, f"content/proposals/{root}.json", f"content/physics/problems/{root}.json"])
                own = tree(merge, [name])
                if not own:
                    raise ValueError("the submitted path is not a blob")
                needs[key] = {*own.values(), *on_main.values(),
                              *(blob for name, blob in known.items() if name != CATALOGUE)}
                asked_size[key] = name, merge, own[name]
        except Refused:
            raise
        except Exception as error:   # whatever one pull request holds, the others are checked
            leave(key, f"not prepared ({type(error).__name__}: {str(error)[:200]!a})")
    answers = at_once(description, list(asked_size.values()))
    for (key, (name, merge, blob)), answer in zip(asked_size.items(), answers):
        try:
            sizes[key] = size_of(name, merge, blob, answer)
            limit = file_limit(name)
            if limit == file_limit(""):     # (a proof allowed to be larger gets its check, however long)
                own_blob[key] = blob
            if sizes[key] > limit:
                leave(key, f"its file has {sizes[key]:,} bytes, more than the checker limit of {limit:,}")
        except Refused:
            raise
        except Exception as error:
            leave(key, f"not prepared ({type(error).__name__}: {str(error)[:200]!a})")
    while sizes and bytes_before + sum(sizes.values()) > ROUND_BYTES:
        budget_full = True
        most = max(sizes, key=sizes.get)
        leave(most, f"the round's files have more than {ROUND_BYTES:,} bytes together, {sizes[most]:,} of them in its own")
    read = {}
    while True:
        while used and len(set(used_before).union(*used.values())) > ALL:
            budget_full = True
            most = max(used, key=lambda key: len(used[key]))
            leave(most, f"the round's checks would read more than {ALL} merged files, {len(used[most])} of them for it")
        want = {i for key in path for i in (*needs[key], *used[key].values())}
        if lost := absent(want):
            fetch_contents(lost)
            if absent(want):
                raise Failed("GitHub left out files of the round")
        found = False
        for key in list(path):
            try:
                blob = own_blob.pop(key, None)      # (counted once; one whose turn it is gets its check, however long)
                if blob and key not in again and (lines := local("cat-file", "blob", blob).count("\n")) > LINES:
                    long[key] = lines
                    for part in (path, needs, used, sizes, dependencies):
                        part.pop(key, None)
                    log(f"#{key[0]}: its file has {lines:,} lines, set aside")
                    continue
                more = set()
                for blob in {*needs[key], *used[key].values()}:
                    if blob not in read:
                        read[blob] = set(re.findall(r"\b[SR]_[A-Za-z0-9_]+", local("cat-file", "blob", blob)))
                    more |= {name for word in read[blob]
                             for name in (*module.get(word, ()), *changed_modules.get(word, ()))}
                dependencies[key].update(more)
                dependencies[key].update(used[key])
                more -= {*used[key], path[key]}
                if changed & dependencies[key]:
                    leave(key, STALE)
                elif len(used[key]) + len(more) > OWN:
                    leave(key, f"its checks would read more than {OWN} merged files")
                elif more:
                    used[key].update(tree("HEAD", sorted(more)))
                    found = True
            except Exception as error:
                leave(key, f"not prepared ({type(error).__name__}: {str(error)[:200]!a})")
        if not found:
            return path, sorted(set().union(*used.values())), left, sum(sizes.values()), budget_full


def screen(candidates, merges, enough):
    """The first of `candidates` whose merge commit GitHub made for an earlier head: up to where `enough` others are found.

    A round read the trees of all of them to find that out, and half of its places went to them (24 Dec). The commits
    alone are 1 KB each. They are read in a repository of their own: this one's reads would take a commit it already has
    for a whole one. A refused read only means that the round finds them itself, as before."""
    if len(candidates) <= 500:
        return []
    asked = candidates[:SCREEN]
    try:
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as alone_there:
            local("init", "-q", "--bare", alone_there)
            # (no maintenance: Git would still write there, in the background, while it is removed)
            remote("-C", alone_there, "-c", "maintenance.auto=false", "fetch", "-q", "--no-tags", "--no-write-fetch-head",
                   "--depth", "1", "--filter=tree:0", "--stdin", local("remote", "get-url", "origin").strip(), tries=2, limit=90,
                   lines=[f"+{merges[key]}:refs/m/{key[0]}" for key in asked])
            (Path(alone_there) / "shallow").unlink(missing_ok=True)     # (it hides the parents)
            rows = local("-C", alone_there, "rev-list", "--no-walk=unsorted", "--parents", "--stdin",
                         input="".join(f"{merges[key]}\n" for key in asked)).splitlines()
    except (Failed, OSError, subprocess.SubprocessError) as error:
        log(f"merge commits not read first ({str(error)[-200:]})")
        return []
    parents = {commit: more for commit, *more in map(str.split, rows)}
    stale = []
    for key in asked:
        if not enough:
            break
        if len(parents.get(merges[key], ())) == 2 and parents[merges[key]][1] != key[1]:
            stale.append(key)
        else:
            enough -= 1
    log(f"{len(stale)} of the next {len(asked)} have a merge commit of another head, left out of this round")
    return stale


def read_round(out, count, first, hints, hold, now):
    """([(number, head, merge commit, file)] of this round, the merged files their checks read, {key: why left out})."""
    compared_main = None
    remaining = BACKFILL
    resume = table(out / "round-next")
    module = module_paths(local("ls-tree", "-z", "--name-only", "HEAD", "statements/", "reductions/").split("\0"))
    rechecks = heads(out / "recheck.tsv")
    confirmed = None
    for attempt in range(3):
        refs = {"head": {}, "merge": {}}
        current_main = None
        for row in remote("ls-remote", "origin", "refs/heads/main", "refs/pull/*/head", "refs/pull/*/merge").splitlines():
            if found := re.fullmatch(r"([0-9a-f]{40})\trefs/heads/main", row):
                current_main = found[1]
            if found := re.fullmatch(r"([0-9a-f]{40})\trefs/pull/([1-9]\d*)/(head|merge)", row):
                refs[found[3]][found[2]] = found[1]
        if current_main is None:
            raise Failed("current main missing from the ref listing")
        if current_main != compared_main:
            if current_main != local("rev-parse", "HEAD").strip():
                remote("fetch", "-q", "--no-tags", "--no-write-fetch-head", "--depth", "1", "--filter=blob:none",
                       "origin", current_main)
            changed = main_changes(current_main)
            compared_main = current_main
        global_change = any(name.startswith("data/") or name in CHECK_TOOLS or name.rsplit("/", 1)[-1] in LEAN_CHECK_TOOLS
                            for name in changed)
        # GitHub keeps refs/pull/<n>/merge only while the pull request is open and can be merged.
        merges = {(number, refs["head"][number]): merge for number, merge in refs["merge"].items()
                  if number in refs["head"]}
        # Some open pulls advertise only a merge. Spend at most one query per round,
        # only for exact rechecks. A fresh listing must still show that same merge.
        if confirmed is None:
            confirmed = {}
            missing = {n: refs["merge"][n] for n, _ in rechecks
                       if n not in refs["head"] and n in refs["merge"] and len(n) <= 9}
            if missing:
                from verify_writer_head import confirmed_heads
                try:
                    # A permanently unreadable prefix must not block later pulls.
                    batch = missing if len(missing) <= 64 else {n: missing[n] for n in random.sample(list(missing), 64)}
                    live = confirmed_heads(os.environ["GITHUB_REPOSITORY"], batch)
                    confirmed = {(n, h): batch[n] for n, h in rechecks
                                 if n in batch and live.get(f"refs/pull/{n}/head") == h}
                except (AttributeError, IndexError, KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError):
                    log("could not verify omitted pull heads; leaving them for a later round")
        for (n, h), merge in confirmed.items():
            if n not in refs["head"] and refs["merge"].get(n) == merge:
                merges[n, h] = merge
        candidates = choose(out, merges, first, hints, hold, now, count)
        candidates = candidates[len(again):]
        if resume:
            candidates = resumed(candidates, resume[0][0], first, hints, heads(out / "tried.tsv"))
        if (Path(__file__).resolve().parent / "merger-retry").is_file():
            from merger_retry import batch_candidates
            priority, _ = batch_candidates(out, Path(__file__).resolve().parents[1], now)
            candidates = [k for k in candidates if k in priority] + [k for k in candidates if k not in priority]
        long.clear()
        candidates = again + candidates     # (before the resume point, else their turn would come after 20,000 others)
        # Head refs can outlive a closed PR. Record their absence of a merge ref without claiming they are open,
        # issuing a verdict, or consuming retries. In particular an open head-only PR must never disappear silently.
        left = {(number, head): "no merge ref; deferred (open state not verified)"
                for number, head in refs["head"].items() if number not in refs["merge"]}
        old = dict.fromkeys(screen(candidates, merges, 3 * count), OTHER_HEAD)
        candidates = [key for key in candidates if key not in old]
        left.update(old)
        reviewed = heads(out / "reviewed.tsv")
        unreported = {}
        for key, value in heads(out / "done.tsv").items():
            if (key not in reviewed and key in merges and len(value) > 1 and value[1].startswith("proofs/")
                    and 0 <= now - int(value[0]) < PENDING):
                name = value[1]
                unreported[name] = min(int(key[0]), unreported.get(name, int(key[0])))
        rows, used, seen, total_bytes = [], set(), set(), 0
        try:
            while candidates and len(rows) < count and remaining:
                # Backfill within a fixed fetch budget. Unexamined PRs keep their turns and retry counts.
                remaining -= 1
                width = count - len(rows)
                taken, candidates = candidates[:width], candidates[width:]
                try:
                    remote("fetch", "-q", "--no-tags", "--no-write-fetch-head", "--depth", "2", "--filter=blob:none", "--stdin",
                           "origin", lines=[f"+{merges[key]}:refs/oma/m/{key[0]}" for key in taken])
                    path, more, deferred, byte_count, budget_full = files(taken, merges, seen, unreported, module, changed,
                                                                        used, total_bytes)
                except Failed as error:
                    if not rows:
                        raise
                    # Those already read are complete: only this fetch is given up, its pull requests keep their turns.
                    candidates = taken + candidates
                    summary.append(f"The round stops at {len(rows)} of {count} pull requests: a later read failed")
                    log(f"{summary[-1]} ({error})")
                    break
                left.update(deferred)
                used.update(more)
                total_bytes += byte_count
                for key, name in path.items():
                    if name != "-":
                        seen.add(name)
                    rows.append((*key, merges[key], name))
                if global_change or budget_full:
                    break
        except Failed as error:
            if attempt == 2 or not remaining or waited > PATIENCE / 2:
                raise
            log(f"merge commits changed since the listing ({error}): listed again")
            continue
        # Persist progress even if every examined PR was unrelated or a duplicate. Failed attempts never advance it.
        if candidates:
            (out / "round-next").write_text(f"{candidates[0][0]}\n")
        else:
            (out / "round-next").unlink(missing_ok=True)
        return rows, sorted(used), left


def pack(source, used):
    """main and the round's commits, for the jobs: the checkout's .git, which holds no credential, and the list of the
    statements and reductions they put beside main's tools and data."""
    Path(".git/round-files").write_text("".join(f"{name}\n" for name in used), "utf-8", "surrogateescape")
    source.mkdir(parents=True, exist_ok=True)
    subprocess.run(["tar", "-cf", source / "source.tar", "--exclude=.git/index", "--exclude=.git/hooks", ".git"], check=True)
    with open(source / "source.tar", "rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()


def main():
    out, now = Path(os.environ["OUT"]), int(time.time())
    here = Path(__file__).resolve().parent
    sys.path.insert(0, str(here.parent / "tools"))
    from batch_routes import hints
    number = re.search(r"^\s*(\d+)", (here / "batch-check-round").read_text(), re.M)
    if number and int(number[1]):
        complete_census(out)
    last = table(out / "round-at")
    count = size(int(number[1]) if number else 0, int(last[0][0]) if last else 0, now)
    first = {key: place for place, key in enumerate(heads(here / "batch-check-first.tsv"))}
    if (here / "merger-retry").is_file():
        from merger_retry import batch_candidates
        retry_first, _ = batch_candidates(out, here.parent, now)
        first.update(retry_first)
    rows, used, left = [], [], {}
    if count:
        rows, used, left = read_round(out, count, first, hints(now), os.environ.get("BATCH_HF_HOLD") or "", now)
    jobs = min(SHARDS, len(rows))
    result = {"count": len(rows), "shards": json.dumps(list(range(jobs)))}
    tried, recheck, done = heads(out / "tried.tsv"), heads(out / "recheck.tsv"), heads(out / "done.tsv")
    if rows:
        with open(out / "round.tsv", "w") as table_file, open(out / "recheck.tsv", "a") as rechecked:
            load = [0] * jobs       # (in turn, unless a job has one to check alone)
            placed = []             # (each one's job, for tools/merger_retry.py)
            for row in rows:
                key = row[:2]
                job = load.index(min(load))
                load[job] += ALONE if key in alone else 1
                placed.append(job)
                print(job, *row, *(["alone"] if key in alone else []), sep="\t", file=table_file)
                if key not in recheck and (key in first or key in done or key in tried):
                    print(*key, (done.get(key) or [0])[0], sep="\t", file=rechecked)
        result.update(commit=local("rev-parse", "HEAD").strip(), sha256=pack(Path(os.environ["SOURCE"]), used))
    if rows or left:
        for key in (*(row[:2] for row in rows), *(key for key in left if not left[key].startswith("no merge ref;")
                                                  and (left[key] != STALE or key not in again))):     # (not one more week for that)
            tried[key] = [str(int((tried.get(key) or [0])[0]) + 1), str(now)]
        (out / "tried.tsv").write_text("".join("\t".join([*key, *value]) + "\n" for key, value in tried.items()))
        (out / "round-at").write_text(f"{now}\n")
    if (here / "merger-retry").is_file():
        from merger_retry import reserve_batch
        reserve_batch(out, here.parent, rows, placed if rows else [], now, os.environ.get("GITHUB_RUN_ID", ""))
    if long:
        with open(out / "memory.tsv", "a") as kept:
            kept.writelines(f"{key[0]}\t{key[1]}\t0\t{now}\n" for key in long)
        waiting.update({key: ("large, to check alone", 0, now + WEEK) for key in long})
        summary.append(f"{len(long)} more with over {LINES:,} lines set aside: " + " ".join(f"#{key[0]}" for key in long))
    taken = {row[:2] for row in rows}
    if left or waiting:
        (out / "deferred.tsv").write_text("".join(
            [f"{key[0]}\t{key[1]}\t{why}\n" for key, why in left.items()] +
            [f"{key[0]}\t{key[1]}\t{why}\t{times}\t{time.strftime('%Y-%m-%dT%H:%MZ', time.gmtime(when))}\n"
             for key, (why, times, when) in waiting.items() if key not in taken and key not in left]))
    headless = sum(why.startswith("no merge ref;") for why in left.values())
    if headless:        # (nearly all are closed: 230,000 lines on 24 Dec, and GitHub then shows none of the page)
        summary.append(f"{headless} pull requests with no merge ref: closed, or in conflict")
    if len(left) > headless:
        named = [f"#{key[0]}: {why}" for key, why in left.items() if not why.startswith("no merge ref;")]
        summary.append(f"{len(named)} pull requests left out of this round:")
        summary.extend(named[:NAMED])
        if len(named) > NAMED:
            summary.append(f"and {len(named) - NAMED} more")
    with open(os.environ.get("GITHUB_STEP_SUMMARY", os.devnull), "a", encoding="utf-8") as page:
        page.writelines(f"- {line}\n" for line in summary)
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as outputs:
        outputs.writelines(f"{key}={value}\n" for key, value in result.items())
    log(f"{len(rows)} pull requests for {jobs} jobs, with {len(used)} merged files; "
        f"{reads} Git reads, {refused} refused, {waited:.0f} s waited")


if __name__ == "__main__":
    try:
        main()
    except Failed as failure:
        log(f"no round: {failure}")
        sys.exit(1)
