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

Order: the listed ones as listed, then data/verification_priority.txt, then every open one with no verdict (what
tools/batch_census.sh lists in recheck.tsv counts as without one): those that hold one file for an open problem of
ours, then those whose one file could replace a longer proof on main, then the others, oldest first in each group. One
place in five goes to the oldest whatever its group and tries, so none waits for good. A file's credit goes to the
first who filed it: none is taken for a file while an older one waiting holds it, or has not been looked at (class
Order). What a pull request holds is asked once per head through the API, with no Git read, and kept in kinds.tsv: MANY
in one GraphQL query, then one by one those it did not say (LOOKS a run at most, 5 for each place; CATCH_UP while more
than LOOKS were never looked at and the token has over SPARE calls left). One that touches none of proofs/,
reductions/, statements/ is never taken. One the merger has already answered is never taken. One that a round took
without giving its verdict (a job died, a fault) is taken again: three times, then once a day, and the run's summary
names those waiting for that. One pull request never stops a round: one that cannot be prepared, whose file is larger
than the checker's per-problem limit (tools/large_proofs.txt; its size is asked first, one API call each) or whose
checks would read too many merged files (OWN) is left out of it, and that counts as a try. One put off because main
changed what its check reads is not at fault: that counts as none, and it keeps its turn.
A read that GitHub refuses is asked again, for 12 minutes in all; refused to the end, the census job fails, no other job
starts, and no pull request gets a verdict, a fault or a try counted.

Reads  $OUT (the census), the checkout it runs in.  Writes  $OUT/round.tsv (job, number, head, merge commit, file),
$OUT/tried.tsv (number, head, times taken, when), $OUT/kinds.tsv (number, head, file, "several" or "none"), $OUT/round-
at, $OUT/recheck.tsv (rows added: tools/batch_verdicts.sh then gives the new verdict an id of its own),
$SOURCE/source.tar, and count, shards, commit, sha256 to GITHUB_OUTPUT.
"""
from concurrent.futures import ThreadPoolExecutor
import functools
import gzip
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import time
from urllib.parse import quote

SHARDS = 16         # jobs at most (tools/batch_check_yml.py SHARDS)
MOST = 240          # pull requests in one round at most, whatever the control file says
BACKFILL = 3        # merge-commit fetches per round at most, including listing retries
PENDING = 6 * 3600  # an unreported answer reserves its path for at most the census recovery window
TIMES = 3           # rounds that may take a pull request without a verdict before it is taken once a day only
DAY = 86400
OWN = 500           # merged files the checks of one pull request may read
ALL = 3000          # and those of one round: above it, the pull request that asks for the most is left out
ROUND_BYTES = 40_000_000   # and those of one round together: above it, the largest is left out
PATIENCE = 720      # seconds this script may spend in pauses and in reads that timed out, in all
LOOKS = 600         # REST calls one run may make to learn what pull requests hold, at most
CATCH_UP = 1500     # the same, while more than LOOKS pull requests were never looked at
SPARE = 6000        # calls the token must have left this hour for that: the other lanes use the same ones
LOOK_SECONDS = 420  # and the time that may take, in both cases
ASKED = []          # one entry for each of those calls
MANY = 100          # pull requests asked about in one GraphQL query, before those calls
PASSES = 8          # times a round's choice is made again, without those in conflict
RELIST = 60         # seconds spent looking after which GitHub's list is read again
OTHER = "its merge commit is of another head"
POINTS = 400        # GraphQL points the hour must have left for that
ELDERS = 5          # one place in so many goes to the oldest pull request left, whatever it holds
UNMERGED = 100      # open or closed, those with no merge ref that the run names, the newest: it counts the others
CATALOGUE = "data/catalog.json"
FOLDERS = ("proofs/", "reductions/", "statements/")
STALE = "checker inputs differ between the census snapshot and current main"
CHECK_TOOLS = {"tools/lint.py", "tools/prooflen.py", "tools/proof_checkout.py", "tools/check.sh",
               "tools/large_proofs.txt"}
LEAN_CHECK_TOOLS = {"oma_stage.lean", "oma_guard.lean", "oma_audit.lean"}
FILE = re.compile(r"(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean")
REFUSED = re.compile(r"returned error: (429|5\d\d)|HTTP (429|5\d\d)|Too Many Requests|rate limit|unable to access|"
                     r"RPC failed|\bEOF\b|hung up|unexpected disconnect|connecti(on|ng)|dial tcp|handshake|timed out", re.I)
waited = reads = refused = 0
summary = []        # lines for the run's page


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


def remote(*args, lines=(), program="git"):
    """One Git read (or API call: gh), asked again with growing pauses and jitter while GitHub refuses it."""
    global waited, reads, refused
    pause = 15
    while True:
        reads += program == "git"
        try:
            done = subprocess.run([program, *args], input="".join(f"{line}\n" for line in lines), stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, encoding="utf-8", errors="replace", timeout=300)
            if done.returncode == 0:
                return done.stdout
            error = done.stderr.strip()[-300:]
        except subprocess.TimeoutExpired:
            error = "timed out"
            waited += 300
        if not REFUSED.search(error):
            raise Failed(error)
        refused += 1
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
        "round-at": r"\d+\n",
    }.items():
        try:
            rows = (out / name).read_text().splitlines(keepends=True)
        except OSError as error:
            raise Failed(f"incomplete census: {name}") from error
        if any(not re.fullmatch(pattern, row) for row in rows) or (name == "round-at" and len(rows) != 1):
            raise Failed(f"incomplete census: malformed {name}")


def size(per_hour, last, now):
    """The round's share of the hour since the last one, so that the rate holds however often the workflow starts."""
    return min(MOST, int(per_hour * min(3600, max(0, now - last)) / 3600))


def choose(out, open_heads, first, hints, hold, now):
    """Every pull request a round may take, in order: [(number, head)]."""
    done, reviewed, queued, recheck, tried = (heads(out / name) for name in (
        "done.tsv", "reviewed.tsv", "green-queue.tsv", "recheck.tsv", "tried.tsv"))
    rejected = heads(out / "rej.tsv")
    found, given_up = [], []
    for key in open_heads:
        if key in reviewed or key in queued or f"|{key[0]}@{key[1]}|" in hold:
            continue
        times, last = map(int, tried.get(key) or (0, 0))
        when, mark = 0, None
        if key in done:
            when, mark = int(done[key][0]), "".join(done[key][1:])
        if times:
            if when >= last and mark != "fault" and key not in recheck:
                continue
            if times >= TIMES and now - last < DAY:
                given_up.append(key[0])
                continue
        elif key in first:
            # Listed because its only verdict is a fault of ours, which the census can hold as a rejection.
            if mark not in (None, "fault") and key not in recheck:
                continue
        elif key not in recheck and (mark is not None or key in rejected):
            continue
        found.append((0 if key in first else 1 if key in hints else 2, times, first.get(key, 0), int(key[0]), key))
    if given_up:
        summary[:] = [f"{len(given_up)} pull requests taken {TIMES} times or more with no verdict, tried once a day only: "
                      + " ".join(f"#{number}" for number in given_up)]
        log(summary[0][:400])
    stale = [key for key in first if key not in open_heads]
    log(f"{len(first)} listed first: {len(stale)} closed, in conflict or changed since, "
        f"{sum(key in reviewed for key in first)} answered by the merger, {sum(row[0] == 0 for row in found)} to check")
    log(f"{len(open_heads)} open and mergeable, {len(found)} to check")
    return [row[-1] for row in sorted(found)]


def ask(path, query):
    """One REST read, never insisted on: this decides an order, not a verdict. None: no answer."""
    if path != "rate_limit":   # (that one is free)
        ASKED.append(path)
        path = f"repos/{os.environ['GITHUB_REPOSITORY']}/{path}"
    try:
        done = subprocess.run(["gh", "api", path, "--jq", query],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, encoding="utf-8", timeout=30)
        return json.loads(done.stdout) if done.returncode == 0 else None
    except (OSError, ValueError, subprocess.TimeoutExpired):
        return None


def query(fields):
    """One GraphQL query about the repository, one point or two of the hour's 1,000: its answer. None: no answer; False:
    fewer than POINTS left, which the merger needs."""
    owner, _, name = os.environ["GITHUB_REPOSITORY"].partition("/")
    text = "query($owner:String!,$name:String!){rateLimit{remaining} repository(owner:$owner,name:$name){" + fields + "}}"
    try:
        done = subprocess.run(["gh", "api", "graphql", "--input", "-"], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              input=json.dumps({"query": text, "variables": {"owner": owner, "name": name}}),
                              encoding="utf-8", timeout=30)
        data = json.loads(done.stdout)["data"]
        return data["repository"] if data["rateLimit"]["remaining"] >= POINTS else False
    except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.TimeoutExpired):
        return None


def look_many(keys):
    """What the heads of up to MANY pull requests change (REST: a call for each): {key: kind}, without those GitHub said
    nothing of, or not all, or not of this head. None or False: as query()."""
    said = query(" ".join(f"p{key[0]}:pullRequest(number:{key[0]}){{headRefOid files(first:50){{totalCount nodes{{path changeType}}}}}}"
                          for key in keys))
    if not said:
        return said
    found = {}
    for key in keys:
        try:
            row = said[f"p{key[0]}"]
            names = [node["path"] for node in row["files"]["nodes"]]
            # (the old name of a file renamed or copied is not said: it could be a submission's)
            moved = any(node["changeType"] in ("RENAMED", "COPIED") for node in row["files"]["nodes"])
            if row["headRefOid"] == key[1] and names and len(names) == row["files"]["totalCount"] and not moved:
                found[key] = kind_of(names)
        except (KeyError, TypeError):
            continue
    return found


def merged_heads(asked):
    """{merge commit: the head it was made of} for the pull requests `asked` ({number: merge commit}), by what GitHub says now:
    with "?" before when the pull request has another head by now, "closed" when it is not open. Those it says nothing of are
    left out: files() finds a late one too, but only once it has taken a place."""
    found, rows = {}, list(asked.items())
    with ThreadPoolExecutor(4) as four:
        answers = four.map(query, [" ".join(
            f'p{number}:pullRequest(number:{number}){{state headRefOid}} '
            f'm{number}:object(oid:"{merge}"){{... on Commit{{parents(first:3){{nodes{{oid}}}}}}}}'
            for number, merge in rows[at:at + MANY]) for at in range(0, len(rows), MANY)])
        said = {name: value for answer in answers if answer for name, value in answer.items()}
    for number, merge in rows:
        try:
            parents = [node["oid"] for node in said[f"m{number}"]["parents"]["nodes"]]
            state, head = said[f"p{number}"]["state"], said[f"p{number}"]["headRefOid"]
            found[merge] = "closed" if state != "OPEN" else "?" * (parents[1:] != [head]) + "".join(parents[1:2])
        except (KeyError, TypeError):
            continue
    return found


def look(key, merge):
    """What a pull request's head changes: its one file, "several", or "none" when it touches no submission folder; None
    when GitHub did not say, or not of this head (it makes the merge commit again some time after a push)."""
    said = ask(f"commits/{merge}?per_page=100", "[[.parents[].sha], [.files[] | .filename, .previous_filename // empty]]")
    if said and len(said[0]) == 2 and said[0][1] == key[1]:
        names = said[1]
    else:
        said = ask(f"pulls/{key[0]}/files?per_page=100",
                   '[[.[].contents_url | split("?ref=")[-1]], [.[] | .filename, .previous_filename // empty]]')
        if not said or not said[0] or {*said[0]} != {key[1]}:
            return None
        names = said[1]
    return kind_of(names, len(names) < 100)   # (a list may stop at 100)


def kind_of(names, whole=True):
    """Its one file; "none": no submission; or "several|<file>|<file>...", its files that could be a submission."""
    if names and whole and not any(name.startswith(FOLDERS) for name in names):
        return "none"
    if len(names) == 1 and FILE.fullmatch(names[0]):
        return names[0]
    return "|".join(["several", *sorted({name for name in names if FILE.fullmatch(name)})])


class Catalogue:
    """What main holds by now, to tell a file for an open problem from the others."""

    def __init__(self):
        self.main = set(local("ls-tree", "-z", "--name-only", "HEAD", *FOLDERS, "content/proposals/",
                              "content/physics/problems/").split("\0"))
        self.twins = dict(both for pair in self.rows("twins.json", "pairs", lambda row: (row[0], row[1]))
                          for both in (pair, pair[::-1]))
        self.formal = set(self.rows("catalog.json", "problems", lambda row: row["id"]))

    def rows(self, name, part, pick):
        """What `pick` gives of each row. An odd one is passed over: this decides an order, it never stops a round."""
        found, odd, data = [], 0, self.read(name)
        rows = data.get(part) if isinstance(data, dict) else None
        for row in rows if isinstance(rows, list) else []:
            try:
                value = pick(row)
                hash(value)
                found.append(value)
            except (KeyError, IndexError, TypeError):
                odd += 1
        if odd or not found:
            log(f"data/{name}: {len(found)} rows read, {odd} not understood; the order does without them")
        return found

    @staticmethod
    def read(name):
        try:
            with (gzip.open if name.endswith(".gz") else open)(Path("data") / name, "rt", encoding="utf-8") as text:
                return json.load(text)
        except (OSError, EOFError, ValueError):
            return {}

    def holds(self, kind):
        """The files one of this kind may count for on today's main. Several files count as the only one that main lacks:
        the merge commit, made again, adds just that one. When main has them all, it may still replace any."""
        if FILE.fullmatch(kind):
            return (kind,)
        names = kind.split("|")[1:]
        new = [name for name in names if name not in self.main]
        return tuple(new or names) if len(new) < 2 else ()

    @functools.cached_property
    def awaiting(self):
        """The problems that may receive a statement (tools/lint.py is_extra)."""
        return ({*self.rows("extra.json", "problems", lambda row: row["id"])}
                | {*self.rows("extra2.json", "rows", lambda row: row[0])}
                | {*self.rows("extra3.json.gz", "rows", lambda row: f"mo-{row[0]}")}
                | {name.rsplit("/", 1)[1][:-5] for name in self.main if name.startswith("content/") and name.endswith(".json")})

    def group(self, kind):
        """0: one file for a problem of ours that main has not proved; 1: one proof that main has, to replace if
        shorter; 2: anything else."""
        if not FILE.fullmatch(kind):
            return 2
        if kind in self.main:
            return 1 if kind.startswith("proofs/") else 2
        name = kind.split("/", 1)[1][:-5]
        if kind.startswith("statements/"):
            return 0 if name in self.awaiting else 2
        # (tools/lint.py already_proved_issues: a twin's proof; for a step or a reduction, its target's and those above it)
        above = [re.sub(r"\.R\d{1,2}$", "", name)] if kind.startswith("reductions/") else []
        target = above[0] if above else name
        while step := re.fullmatch(r"(.+)\.R\d{1,2}\.H[1-4]", above[-1] if above else name):
            above.append(step[1])
        step = re.fullmatch(r"(.+\.R\d{1,2})\.H[1-4]", target)
        ours = target in self.formal or f"statements/{target}.lean" in self.main or (
            step and f"reductions/{step[1]}.lean" in self.main)
        settled = above + [self.twins[one] for one in above or [name] if one in self.twins]
        return 0 if ours and not any(f"proofs/{one}.lean" in self.main for one in settled) else 2


def number_of(key):
    return int(key[0])


class Order:
    """Which pull requests a round takes, by what each holds.

    A file's credit goes to the first who filed it. So one that holds a file is taken only if it is the oldest waiting
    with that file, and only once every older one waiting has been looked at, or is opened in the same round: then
    settle() drops it again if the older one turns out to hold the same file."""

    def __init__(self, out, count):
        self.out, self.count = out, count
        self.looks, self.seconds = min(LOOKS, 5 * count), LOOK_SECONDS     # one allowance for the whole run
        self.catch_up = None
        self.many, self.queried = 3, set()     # queries that may fail before they are given up
        self.spent = 0
        self.silent = set()     # those GitHub said nothing of: asked once a run
        self.kinds = {key: value[0] for key, value in heads(out / "kinds.tsv").items() if value}
        self.tried = heads(out / "tried.tsv")
        self.catalogue = Catalogue()

    def save(self):
        (self.out / "kinds.tsv").write_text("".join(f"{key[0]}\t{key[1]}\t{kind}\n" for key, kind in self.kinds.items()))

    def ask(self, merges, enough):
        """Looks at the oldest not looked at yet, until enough() or the end of the allowance. Those without an answer."""
        silent, began = self.silent, time.monotonic()
        while self.many and self.unknown and time.monotonic() - began < self.seconds:
            some = [key for key in self.unknown if key not in self.queried][:4 * MANY]
            if not some:
                break
            self.queried.update(some)
            with ThreadPoolExecutor(4) as four:
                answers = list(four.map(look_many, [some[at:at + MANY] for at in range(0, len(some), MANY)]))
            for answer in answers:
                self.kinds.update(answer or {})
            self.unknown = [key for key in self.unknown if key not in self.kinds]
            self.many = 0 if False in answers else max(0, self.many - answers.count(None))
            if not self.many:
                log("GitHub answers no query for many pull requests at once: asked one by one")
        if self.catch_up is None:   # (decided once a run)
            left = ask("rate_limit", ".resources.core.remaining") if len(self.unknown) > LOOKS else None
            self.catch_up = isinstance(left, int) and left > SPARE
            if self.catch_up:
                self.looks = CATCH_UP
                log(f"{len(self.unknown)} pull requests never looked at, {left} API calls left: up to {CATCH_UP} now")
        with ThreadPoolExecutor(8) as eight:
            while self.looks > 0 and time.monotonic() - began < self.seconds:
                some = [key for key in self.unknown if key not in silent][:min(40, (self.looks + 1) // 2)]   # (two calls each, at most)
                if not some or not self.catch_up and enough(silent):
                    break
                before = len(ASKED)
                answers = dict(zip(some, eight.map(look, some, [merges[key] for key in some])))
                self.looks -= len(ASKED) - before
                self.kinds.update((key, kind) for key, kind in answers.items() if kind)
                self.unknown = [key for key in self.unknown if key not in self.kinds]
                silent |= {key for key, kind in answers.items() if not kind}
                if sum(map(bool, answers.values())) < len(some) / 2:
                    log("GitHub does not say what pull requests hold: this round goes by age")
                    break
        self.seconds -= time.monotonic() - began
        self.spent += time.monotonic() - began
        return silent

    def arrange(self, keys, held, listed, merges, pending, count):
        """The round: `keys` are those that may be taken, the listed ones first; `held` wait for someone else's answer, or were
        examined in this round. `pending`: {file: the oldest number whose accept the merger has not reported yet}."""
        self.count, self.pending = count, pending
        self.kinds = {key: kind for key, kind in self.kinds.items() if key in merges}
        self.waiting = sorted({*keys, *held}, key=number_of)
        self.unknown = [key for key in self.waiting if key not in self.kinds]
        self.holds = functools.cache(self.catalogue.holds)
        group = functools.cache(lambda kind: min(map(self.catalogue.group, self.holds(kind)), default=2))
        fresh = {key for key in keys if key not in self.tried}
        ahead = [key for key in keys if key in listed]

        def described(silent=()):   # every one waiting that is older than this number has been looked at
            return min((number_of(key) for key in self.unknown if key not in silent), default=float("inf"))

        def enough(silent):
            limit = described(silent)
            best = sum(number_of(key) < limit and group(self.kinds.get(key, "")) == 0 for key in fresh)
            return best >= self.count and not any(number_of(key) > limit for key in ahead)

        silent = self.ask(merges, enough)
        self.save()
        order, may = [], {*keys}
        # Those GitHub said nothing of are opened, a few a round: the ones filed after them wait for that.
        self.opened = [key for key in sorted(silent, key=number_of) if key in may][:max(1, self.count // ELDERS)]
        order += self.opened[:self.count]
        self.unknown = [key for key in self.unknown if key not in order]
        self.owners()
        ages = [key for key in self.waiting if key in may and self.kinds.get(key) != "none"]
        best = sorted((key for key in ages if key in self.kinds),
                      key=lambda key: (group(self.kinds[key]), key in self.tried, number_of(key)))
        places = self.count - len(order) - sum(self.free(key) for key in ahead)
        rows = {"listed": ahead, "best": best, "oldest": ages}
        while len(order) < self.count:
            place = places - (self.count - len(order))
            elder = place >= 0 and (place % ELDERS == ELDERS - 1 or places < ELDERS and place == places - 1)
            taken = {*order}
            for name in ("listed", "oldest") if elder else ("listed", "best"):
                key = next((key for key in rows[name] if key not in taken and self.free(key)), None)
                if key:
                    break
            oldest = self.unknown[0] if self.unknown else None
            if oldest and (key is None or elder and name == "oldest" and number_of(oldest) < number_of(key)):
                if oldest not in may:   # held: nothing filed after it can be taken
                    if key is None:
                        break
                else:
                    key = oldest
                    self.opened.append(key)
                    self.unknown.pop(0)
            if key is None:
                break
            order.append(key)
        groups = [sum(group(self.kinds[key]) == which for key in best) for which in range(3)]
        log(f"waiting: {groups[0]} with one file for an open problem, {groups[1]} whose proof main has, {groups[2]} others, "
            f"{sum(self.kinds.get(key) == 'none' for key in keys)} that are no submission, {len(self.unknown)} not looked at "
            f"yet; {self.looks} looks left")
        return order

    def owners(self):
        self.owner = {}
        for key in self.waiting:
            for name in self.holds(self.kinds.get(key, "")):
                self.owner.setdefault(name, key)

    def free(self, key):
        """Whether this one may be taken now without passing an older one."""
        kind = self.kinds.get(key)
        if kind in (None, "none"):
            return False
        names = self.holds(kind)
        return not names or (not self.unknown or number_of(key) < number_of(self.unknown[0])) and all(
            self.owner[name] == key and self.pending.get(name, number_of(key)) >= number_of(key) for name in names)

    def settle(self, path, seen):
        """After the round's merge commits were opened (`seen`: what each holds): those to put back, for an older one."""
        self.kinds.update(seen)
        self.save()
        self.owners()
        blind = min((number_of(key) for key in (*self.opened, *self.unknown) if key not in self.kinds),
                    default=float("inf"))
        return [key for key, name in path.items() if name != "-" and (
            self.owner.get(name, key) != key or number_of(key) > blind)]


def tree(commit, names):
    """{path: blob id} of those of `names` that `commit` has."""
    rows = local("--literal-pathspecs", "ls-tree", "-z", commit, "--", *names).split("\0")[:-1] if names else []
    return {row.split("\t", 1)[1]: row.split()[2] for row in rows if row.split()[1] == "blob"}


def absent(ids):
    rows = local("cat-file", "--batch-check=%(objectname)", input="".join(f"{i}\n" for i in sorted(ids))).splitlines()
    return {row.split()[0] for row in rows if row.endswith(" missing")}


def size_of(name, merge, blob):
    """The size of a pull request's file, from GitHub's description of it: nothing is downloaded with Git before this."""
    size, found = remote("api", f"repos/{os.environ['GITHUB_REPOSITORY']}/contents/{quote(name)}?ref={merge}",
                         "--jq", "[.size, .sha] | @tsv", program="gh").split()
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


def files(taken, merges, unreported, module, changed, kinds, used_before=(), bytes_before=0):
    """({key: its file, or "-" when the merge changes something else}, the merged files their checks read, {key: why it
    is left out of this round}), all fetched. `kinds` receives what each holds. Two with the same file: Order.settle().

    main has 92,000 statements and reductions. GitHub refuses a read of them all far more often than a short one (22 Dec:
    seven times in a row), and a check reads a few: those the linter wants (tools/proof_checkout.py) and every module
    of theirs that a file names, directly or not. A module main does not have stays missing, as in a full checkout."""
    from proof_checkout import lint_prerequisites
    path, needs, used, sizes, parents, left, dependencies = {}, {}, {}, {}, {}, {}, {}
    changed_modules = module_paths(changed)
    budget_full = False

    def leave(key, why):
        left[key] = why
        for part in (path, needs, used, sizes, dependencies):
            part.pop(key, None)
        log(f"#{key[0]}: {why}, left out of this round")

    for row in local("log", "--no-walk=unsorted", "--format=%H %P", *(merges[key] for key in taken)).splitlines():
        commit, *parents[commit] = row.split()
    for key in taken:
        merge = merges[key]
        if len(parents[merge]) != 2 or parents[merge][1] != key[1]:
            leave(key, OTHER)
            continue
        try:
            change = local("diff-tree", "-r", "--no-renames", "--name-status", "-z", parents[merge][0], merge)
            change = change.split("\0")[:-1]
            kinds[key] = kind_of(change[1::2])
            if kinds[key] == "none":
                log(f"#{key[0]}: not a submission, not taken")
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
                if unreported.get(name, int(key[0])) < int(key[0]):
                    for part in (path, needs, used, dependencies):
                        part.pop(key, None)
                    log(f"#{key[0]}: {name} has an earlier pending filing")
                    continue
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
                sizes[key] = size_of(name, merge, own[name])
                limit = file_limit(name)
                if sizes[key] > limit:
                    leave(key, f"its file has {sizes[key]:,} bytes, more than the checker limit of {limit:,}")
        except Refused:
            raise
        except Exception as error:   # whatever one pull request holds, the others are checked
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
            remote("-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q", "--no-tags", "--no-write-fetch-head",
                   "--recurse-submodules=no", "--filter=blob:none", "--stdin", "origin", lines=sorted(lost))
            if absent(want):
                raise Failed("GitHub left out files of the round")
        found = False
        for key in list(path):
            try:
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


def read_round(out, count, first, hints, hold, now):
    """([(number, head, merge commit, file)] of this round, the merged files their checks read, {key: why left out})."""
    compared_main = None
    remaining = BACKFILL
    order, relisted = Order(out, count), False
    # {merge commit: the head it was made of}; "closed" is not kept, since it can be reopened
    made_of = {row[0]: row[1] for row in table(out / "merge-heads.tsv")
               if len(row) == 2 and re.fullmatch(r"\??[0-9a-f]{40}", row[1])}
    module = module_paths(local("ls-tree", "-z", "--name-only", "HEAD", "statements/", "reductions/").split("\0"))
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
        # For some that one is of an older head, since a later push is in conflict: then there is none of today's head. Some
        # are listed with no head (22 Dec: 1,456): tools/batch_verdicts.sh takes no verdict of theirs, so none is checked.
        listed = {*refs["merge"].values()}
        made_of = {merge: head for merge, head in made_of.items() if merge in listed}
        merges = {(number, refs["head"][number]): merge for number, merge in refs["merge"].items() if number in refs["head"]
                  and made_of.get(merge, "").lstrip("?") in ("", refs["head"][number])}
        candidates = choose(out, merges, first, hints, hold, now)
        if headless := len(refs["merge"].keys() - refs["head"].keys()):
            summary[:] = [line for line in summary if "without a head" not in line] + [
                f"{headless} pull requests that GitHub lists without a head are in no round"]
        # Head refs can outlive a closed PR. Record their absence of a merge ref without claiming they are open,
        # issuing a verdict, or consuming retries. In particular an open head-only PR must never disappear silently: the
        # newest are named, the others counted (22 Dec: 240,000, nearly all closed, more than the run's page can hold).
        unmerged = sorted((int(number) for number in refs["head"] if number not in refs["merge"]), reverse=True)
        left = {(str(number), refs["head"][str(number)]): "no merge ref; deferred (open state not verified)"
                for number in unmerged[:UNMERGED]}
        reviewed = heads(out / "reviewed.tsv")
        unreported = {}
        for key, value in heads(out / "done.tsv").items():
            if (key not in reviewed and key in merges and len(value) > 1 and value[1].startswith("proofs/")
                    and 0 <= now - int(value[0]) < PENDING):
                name = value[1]
                unreported[name] = min(int(key[0]), unreported.get(name, int(key[0])))
        held = [key for key in merges if f"|{key[0]}@{key[1]}|" in hold and key not in reviewed]
        rows, used, examined, total_bytes, again, passes = [], set(), set(), 0, False, 0
        try:
            while len(rows) < count and remaining:
                # Backfill within a fixed fetch budget. Unexamined PRs keep their turns and retry counts, and one examined
                # goes on waiting for the order: a newer one with its file waits too.
                taken = order.arrange([key for key in candidates if key not in examined], [*held, *examined],
                                      {*first, *hints}, merges, unreported, count - len(rows))
                if order.spent > RELIST and not relisted and not rows and attempt < 2:
                    again = relisted = True     # main and the heads have had time to change
                    break
                if not taken:
                    break
                passes += 1
                if passes <= PASSES:
                    # (from the second time on, those that may come next are asked about in the same query)
                    some = dict.fromkeys(taken + (candidates if passes > 1 else []))
                    some = [key for key in some if made_of.get(merges[key], "?")[0] == "?"][:max(MANY, len(taken))]
                    fresh = merged_heads({key[0]: merges[key] for key in some})
                    made_of.update(fresh)
                    if past := [key for key in some if fresh.get(merges[key], key[1]) != key[1]]:
                        log(f"{len(past)} closed, or with no merge commit of their head (in conflict): "
                            + " ".join(f"#{key[0]}" for key in past))
                        for key in past:
                            del merges[key]
                        candidates = [key for key in candidates if key in merges]
                        examined &= merges.keys()
                        held = [key for key in held if key in merges]
                        continue
                remaining -= 1
                remote("fetch", "-q", "--no-tags", "--no-write-fetch-head", "--depth", "2", "--filter=blob:none", "--stdin",
                       "origin", lines=[f"+{merges[key]}:refs/oma/m/{key[0]}" for key in taken])
                kinds = {}
                path, more, deferred, byte_count, budget_full = files(taken, merges, unreported, module, changed, kinds,
                                                                    used, total_bytes)
                later = order.settle(path, kinds)
                examined.update(key for key in taken if key not in later)
                left.update(deferred)
                for key, why in deferred.items():
                    if why == OTHER:
                        made_of[merges[key]] = "?" + local("rev-list", "--parents", "-1", merges[key]).split()[-1]
                used.update(more)
                total_bytes += byte_count
                for key, name in path.items():
                    if key in later:
                        log(f"#{key[0]}: an older pull request holds {name}, or may: left for a next round")
                        continue
                    rows.append((*key, merges[key], name))
                if global_change or budget_full:
                    break
        except Failed as error:
            if attempt == 2 or not remaining or waited > PATIENCE / 2:
                raise
            log(f"merge commits changed since the listing ({error}): listed again")
            continue
        if again:
            log("GitHub's list is read again after the looks")
            continue
        (out / "merge-heads.tsv").write_text("".join(f"{merge}\t{head}\n" for merge, head in made_of.items()))
        if unmerged:
            summary.append(f"{len(unmerged)} pull requests with no merge ref (closed, in conflict, or not computed yet), "
                           f"the newest {min(len(unmerged), UNMERGED)} named below")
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
    rows, used, left = [], [], {}
    if count:
        rows, used, left = read_round(out, count, first, hints(now), os.environ.get("BATCH_HF_HOLD") or "", now)
    jobs = min(SHARDS, len(rows))
    result = {"count": len(rows), "shards": json.dumps(list(range(jobs)))}
    tried, recheck, done = heads(out / "tried.tsv"), heads(out / "recheck.tsv"), heads(out / "done.tsv")
    if rows:
        with open(out / "round.tsv", "w") as table_file, open(out / "recheck.tsv", "a") as again:
            for index, row in enumerate(rows):
                key = row[:2]
                print(index % jobs, *row, sep="\t", file=table_file)
                if key not in recheck and (key in first or key in done or key in tried):
                    print(*key, (done.get(key) or [0])[0], sep="\t", file=again)
        result.update(commit=local("rev-parse", "HEAD").strip(), sha256=pack(Path(os.environ["SOURCE"]), used))
    # (one put off because main changed is not at fault, and a round of nothing else leaves the pace to the next one)
    counted = [*(row[:2] for row in rows), *(key for key, why in left.items() if why not in (STALE, OTHER) and not why.startswith("no merge ref;"))]
    if counted:
        for key in counted:
            tried[key] = [str(int((tried.get(key) or [0])[0]) + 1), str(now)]
        (out / "tried.tsv").write_text("".join("\t".join([*key, *value]) + "\n" for key, value in tried.items()))
        (out / "round-at").write_text(f"{now}\n")
    if left:
        (out / "deferred.tsv").write_text("".join(f"{key[0]}\t{key[1]}\t{why}\n" for key, why in left.items()))
        summary.append(f"{len(left)} pull requests left out of this round:")
        summary.extend(f"#{key[0]}: {why}" for key, why in left.items())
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
