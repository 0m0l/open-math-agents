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

Order: the listed ones as listed, then data/verification_priority.txt, then every open one with no verdict, oldest
first (what tools/batch_census.sh lists in recheck.tsv counts as without one). One the merger has already answered is
never taken. One that a round took without giving its verdict (a job died, a fault) is taken again: three times, then
once a day, and the run's summary names those waiting for that. One pull request never stops a round: one that cannot
be prepared, whose file is larger than the site accepts (FILE_BYTES; its size is asked first, one API call each) or
whose checks would read too many merged files (OWN) is left out of it, and that counts as a try.
A read that GitHub refuses is asked again, for 12 minutes in all; refused to the end, the census job fails, no other job
starts, and no pull request gets a verdict, a fault or a try counted.

Reads  $OUT (the census), the checkout it runs in.  Writes  $OUT/round.tsv (job, number, head, merge commit, file),
$OUT/tried.tsv (number, head, times taken, when), $OUT/round-at, $OUT/recheck.tsv (rows added: tools/batch_verdicts.sh
then gives the new verdict an id of its own), $SOURCE/source.tar, and count, shards, commit, sha256 to GITHUB_OUTPUT.
"""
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
TIMES = 3           # rounds that may take a pull request without a verdict before it is taken once a day only
DAY = 86400
OWN = 500           # merged files the checks of one pull request may read
ALL = 3000          # and those of one round: above it, the pull request that asks for the most is left out
FILE_BYTES = 1_900_000     # a pull request's file, at most: the site's own limit (lib/submitcore.ts LIMITS.fileBytes)
ROUND_BYTES = 40_000_000   # and those of one round together: above it, the largest is left out
PATIENCE = 720      # seconds this script may spend in pauses and in reads that timed out, in all
CATALOGUE = "data/catalog.json"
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


def size(per_hour, last, now):
    """The round's share of the hour since the last one, so that the rate holds however often the workflow starts."""
    return min(MOST, int(per_hour * min(3600, max(0, now - last)) / 3600))


def choose(out, open_heads, first, hints, hold, now):
    """Every pull request a round may take, in order: [(number, head)]."""
    done, reviewed, queued, recheck, tried = (heads(out / name) for name in (
        "done.tsv", "reviewed.tsv", "green-queue.tsv", "recheck.tsv", "tried.tsv"))
    rejected = {**heads(out / "rej.tsv"), **heads(out / "rej-partial.tsv")}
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


def files(taken, merges):
    """({key: its file, or "-" when the merge changes something else}, the merged files their checks read, {key: why it
    is left out of this round}), all fetched.

    main has 92,000 statements and reductions. GitHub refuses a read of them all far more often than a short one (22 Dec:
    seven times in a row), and a check reads a few: those the linter wants (tools/proof_checkout.py) and every module
    of theirs that a file names, directly or not. A module main does not have stays missing, as in a full checkout."""
    from proof_checkout import lint_prerequisites
    module = {}   # (tools/check.sh copy_library: two old names can give the same module; both are read then)
    for name in local("ls-tree", "-z", "--name-only", "HEAD", "statements/", "reductions/").split("\0"):
        if name.endswith(".lean"):
            plain = re.sub(r"[^A-Za-z0-9]", "_", name.split("/", 1)[1][:-5])
            module.setdefault(("S_" if name[0] == "s" else "R_") + plain, []).append(name)
    path, needs, used, sizes, parents, left = {}, {}, {}, {}, {}, {}

    def leave(key, why):
        left[key] = why
        for part in (path, needs, used, sizes):
            part.pop(key, None)
        log(f"#{key[0]}: {why}, left out of this round")

    for row in local("log", "--no-walk=unsorted", "--format=%H %P", *(merges[key] for key in taken)).splitlines():
        commit, *parents[commit] = row.split()
    # when main's commits were made: the one read, and those GitHub merged with
    made = {commit: int(at) for commit, at in (row.split() for row in local(
        "log", "--no-walk=unsorted", "--format=%H %ct", "HEAD", *(p[0] for p in parents.values() if p)).splitlines())}
    read_at = made[local("rev-parse", "HEAD").strip()]
    for key in taken:
        merge = merges[key]
        if len(parents[merge]) != 2 or parents[merge][1] != key[1]:
            leave(key, "its merge commit is of another head")
            continue
        try:
            change = local("diff-tree", "-r", "--no-renames", "--name-status", "-z", parents[merge][0], merge)
            change = change.split("\0")[:-1]
            path[key], needs[key], used[key] = "-", set(), {}
            if len(change) == 2 and change[0] in "AM" and FILE.fullmatch(change[1]):
                name = path[key] = change[1]
                root = name.split("/", 1)[1].split(".", 1)[0]
                wanted = [*lint_prerequisites(name), CATALOGUE]   # what the linter knows a problem by
                known, base = tree("HEAD", wanted), parents[merge][0]
                newer = tree(base, wanted) if made[base] >= read_at else {}
                if newer.keys() - known.keys() or newer and newer.get(CATALOGUE) != known.get(CATALOGUE):
                    # never "send the statement first" or "unknown problem" for what main holds by now
                    leave(key, "main received its problem, statement or reduction, or another catalogue, after this run read it")
                    continue
                used[key] = {name: blob for name, blob in known.items() if name.startswith(("statements/", "reductions/"))}
                on_main = tree("HEAD", [name, f"content/proposals/{root}.json", f"content/physics/problems/{root}.json"])
                own = tree(merge, [name])
                needs[key] = {*own.values(), *on_main.values()}
                if own:
                    sizes[key] = size_of(name, merge, own[name])
                    if sizes[key] > FILE_BYTES:
                        leave(key, f"its file has {sizes[key]:,} bytes, more than the {FILE_BYTES:,} the site accepts")
        except Refused:
            raise
        except Exception as error:   # whatever one pull request holds, the others are checked
            leave(key, f"not prepared ({type(error).__name__}: {str(error)[:200]!a})")
    while sum(sizes.values()) > ROUND_BYTES:
        most = max(sizes, key=sizes.get)
        leave(most, f"the round's files have more than {ROUND_BYTES:,} bytes together, {sizes[most]:,} of them in its own")
    read = {}
    while True:
        while len(set().union(*used.values())) > ALL:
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
                        words = set(re.findall(r"\b[SR]_[A-Za-z0-9_]+", local("cat-file", "blob", blob)))
                        read[blob] = {name for word in words for name in module.get(word, ())}
                    more |= read[blob] - {*used[key]} - {path[key]}
                if len(used[key]) + len(more) > OWN:
                    leave(key, f"its checks would read more than {OWN} merged files")
                elif more:
                    used[key].update(tree("HEAD", sorted(more)))
                    found = True
            except Exception as error:
                leave(key, f"not prepared ({type(error).__name__}: {str(error)[:200]!a})")
        if not found:
            return path, sorted(set().union(*used.values())), left


def read_round(out, count, first, hints, hold, now):
    """([(number, head, merge commit, file)] of this round, the merged files their checks read, {key: why left out})."""
    for attempt in range(3):
        refs = {"head": {}, "merge": {}}
        for row in remote("ls-remote", "origin", "refs/pull/*/head", "refs/pull/*/merge").splitlines():
            if found := re.fullmatch(r"([0-9a-f]{40})\trefs/pull/([1-9]\d*)/(head|merge)", row):
                refs[found[3]][found[2]] = found[1]
        # GitHub keeps refs/pull/<n>/merge only while the pull request is open and can be merged.
        merges = {(number, refs["head"][number]): merge for number, merge in refs["merge"].items()
                  if number in refs["head"]}
        taken = choose(out, merges, first, hints, hold, now)[:count]
        if not taken:
            return [], [], {}
        try:
            remote("fetch", "-q", "--no-tags", "--no-write-fetch-head", "--depth", "2", "--filter=blob:none", "--stdin",
                   "origin", lines=[f"+{merges[key]}:refs/oma/m/{key[0]}" for key in taken])
        except Failed as error:
            if attempt == 2 or waited > PATIENCE / 2:
                raise
            log(f"merge commits changed since the listing ({error}): listed again")
            continue
        rows, seen = [], set()
        path, used, left = files(taken, merges)
        for key, name in path.items():
            if name in seen:
                log(f"#{key[0]}: {name} is already in this round, left for the next one")
                continue
            seen.add(name if name != "-" else key)
            rows.append((*key, merges[key], name))
        return rows, used, left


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
    if rows or left:
        for key in (*(row[:2] for row in rows), *left):
            tried[key] = [str(int((tried.get(key) or [0])[0]) + 1), str(now)]
        (out / "tried.tsv").write_text("".join("\t".join([*key, *value]) + "\n" for key, value in tried.items()))
        (out / "round-at").write_text(f"{now}\n")
    if left:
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
