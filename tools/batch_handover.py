"""Find older shard artifacts for a cold merger's outstanding rows. Never issues a decision."""
import calendar
import datetime
import io
import json
import os
import re
import subprocess
import sys
import time
import zipfile
from pathlib import Path

# Time for the historical reads of one batch_verdicts.sh pass (every 90 s, in the merger's slow poller), and the least
# time left for starting another read (each read is limited to 8 s).
HISTORICAL_SECONDS = 30
HISTORICAL_RESERVE = 4


def inventory(repo, run, read):
    meta = read(f"runs/{run}")
    if not (str(meta["id"]) == run and meta["path"] == ".github/workflows/batch-check.yml"
            and meta["head_branch"] == "main" and meta["event"] in {"push", "schedule", "workflow_dispatch"}
            and meta["repository"]["full_name"] == repo == (meta["head_repository"] or {}).get("full_name")
            and meta["status"] == "completed"):
        return []
    data = read(f"runs/{run}/artifacts?per_page=100")
    artifacts = data["artifacts"]
    if len(artifacts) != data["total_count"] or len(artifacts) > 100:
        raise ValueError("incomplete batch shard inventory")
    return sorted(a["id"] for a in artifacts if type(a["id"]) is int and a["id"] > 0
                  and not a["expired"] and re.fullmatch(r"bv-[0-9]+", a["name"])
                  and str(a["workflow_run"]["id"]) == run)


def checkpoint_rows(path, repo, floor, runs=None):
    boundary = datetime.datetime.fromtimestamp(floor, datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    pending = {run: {} for run in runs} if runs is not None else {}
    base = re.escape(f"https://github.com/{repo}/actions/runs/")
    link = re.compile(base + r"([1-9][0-9]{0,18})#pr-([1-9][0-9]*)-([0-9a-f]{12})")
    for line in path.read_text(errors="replace").splitlines():
        fields = line.split("\t")
        if len(fields) != 8:
            continue
        vid, head, attempt, url, when, conclusion, title, mode = fields
        pr = re.fullmatch(r"batch #([1-9][0-9]*)", title)
        if not pr or not re.fullmatch(r"[0-9a-f]{40}", head):
            continue
        prefix = f"b{pr[1]}-{head[:12]}"
        source = link.fullmatch(url)
        if (mode != "batch" or attempt != "3" or conclusion not in ("success", "failure")
                or not re.fullmatch(prefix + r"(?:-r[1-9][0-9]*)?", vid)
                or not source or (runs is not None and source[1] not in runs)
                or source.groups()[1:] != (pr[1], head[:12])
                or not re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", when)
                or when >= boundary):
            continue
        pending.setdefault(source[1], {})[line] = (vid, int(pr[1]), head)
    return pending


def recovery_runs(control):
    try:
        settings = control.read_text(errors="replace").splitlines()
    except (FileNotFoundError, IsADirectoryError):
        return {}
    if not 1 <= len(settings) <= 8:
        return {}
    runs = {}
    for line in settings:
        setting = re.fullmatch(r"([1-9][0-9]{0,18}) ([1-9][0-9]{9})", line.strip())
        if not setting or setting[1] in runs:
            return {}
        runs[setting[1]] = int(setting[2])
    now = time.time()
    return {run: expiry for run, expiry in runs.items() if expiry > now}


def carry_recovery_rows(root, checkpoint, repo):
    """Keep an outstanding archive target when a hold removed it from the live queue."""
    runs = recovery_runs(root / "base/.github/merger-batch-recovery")
    if not runs:
        return
    # The successor sets its own three-hour floor. A selected run can age past it during handover.
    archived = checkpoint_rows(root / "restored-queue.tsv", repo, int(time.time()) + 1, runs)
    targets = [(row, vid, pr, head) for run_rows in archived.values() for row, (vid, pr, head) in run_rows.items()]
    waiting = {(vid, head) for _, vid, _, head in targets}
    if not waiting:
        return
    queue = checkpoint / "queue.tsv"
    terminated = True
    with queue.open(errors="replace") as queued:
        for line in queued:
            terminated = line.endswith("\n")
            fields = line.split("\t", 3)
            if len(fields) == 4 and fields[2] == "3":
                waiting.discard((fields[0], fields[1]))
    if not waiting:
        return
    missing = [(row, vid + ".3", f"pr.{pr}.{head}") for row, vid, pr, head in targets if (vid, head) in waiting]
    receipts = {key for _, run_key, head_key in missing for key in (run_key, head_key)}
    with (checkpoint / "done.list").open() as listed:
        given = receipts.intersection(line.rstrip("\n") for line in listed)
    rows = [row for row, run_key, head_key in missing if run_key not in given and head_key not in given]
    if rows:
        with queue.open("a") as output:
            if not terminated:
                output.write("\n")
            output.writelines(row + "\n" for row in rows)


# ---- accepts set aside for their title (.github/merger-batch-again.tsv, 22 Dec 2026) ----------------------------------
# The merger used to skip every "[batch]" title, so the batch checker's accepts of one-file ones were answered and lost.
# This gives a listed one to the merger once more WITHOUT a second Lean check, only when all of this holds, each read
# when it is given: the head is still the one judged and mergeable; the accept is in the "bcensus" artifact of a completed
# batch-check.yml run of main (never a pull request's run), by the stock check, under seven days old; the checker's files,
# the Lean and Mathlib pin and every statement or reduction the file rests on are byte for byte what they were when it was
# judged; its path is free and its problem is not flagged or settled elsewhere. Otherwise it goes to the batch checker for
# a new check (or, when its path is taken or its problem held, nowhere). Then it is an ordinary row: verdict_one.sh runs the
# trusted lint on today's main, the filing order, the holds, the credit. At most AGAIN_OPEN at a time, oldest first.
# Lines: "<pr> <head> <run> <path> <expiry>" and "same <checker file> <blob>": an earlier version of that file which was
# read and found to judge alike. Folders: those of .github/merger-one-file-batch; without that switch nothing is given.
AGAIN_OPEN = 32          # (8 until 23 Dec: about 35 an hour, while the review slots were mostly free)
AGAIN_SECONDS = 30       # of the pass (it runs in the merger's loop); what was read is kept for the next one
AGAIN_AGE = 7 * 86400
AGAIN_HOLD = 6 * 3600   # a given row counts against AGAIN_OPEN this long (one held for longer stops no other)
AGAIN_LATER = 3 * 3600   # a given row that something passing stopped (tools/verdict_one.sh one_file_batch_later) waits this long
AGAIN_RUN_SECONDS = 6 * 3600   # a job's longest life: the main a worker judged on is at most this much older
CHECKER = ("tools/check.sh", "tools/oma_guard.lean", "tools/oma_audit.lean", "tools/oma_stage.lean", "tools/batch_check.sh")
PIN = "data/catalog.json"


class Unread(Exception):
    """Not known now: tried again on a later pass."""


class Again:
    def __init__(self, root, repo, now=None):
        self.root, self.repo, self.now = root, repo, now or time.time()
        self.base, self.done, self.dir = root / "base", root / "done", root / "batchv" / "again"
        self.deadline = time.monotonic() + AGAIN_SECONDS

    def log(self, text):
        with (self.root / "vlog.txt").open("a") as out:
            out.write(time.strftime("%H:%M:%S ", time.gmtime()) + text + "\n")

    def git(self, *args):
        return subprocess.run(["git", "--no-lazy-fetch", "-C", str(self.base), *args], capture_output=True, text=True,
                              timeout=20, check=True).stdout

    def api(self, endpoint, raw=False, limit=20):
        left = min(limit, self.deadline - time.monotonic())
        if left < 3 or (self.root / "budget_low").exists():
            raise Unread("no time or allowance left")
        accept = ["-H", "Accept: application/vnd.github.raw"] if raw else []
        got = subprocess.run(["gh", "api", f"repos/{self.repo}/{endpoint}", *accept], capture_output=True, timeout=left)
        if got.returncode:
            if b"HTTP 404" in got.stderr:
                return None
            raise Unread(endpoint.split("?")[0])
        return got.stdout if raw else json.loads(got.stdout)

    def control(self):
        rows, same = {}, set()
        try:
            lines = (self.base / ".github/merger-batch-again.tsv").read_text().splitlines()
            words = (self.base / ".github/merger-one-file-batch").read_text().splitlines()[0].split()
        except (OSError, IndexError):
            return {}, same
        if not words or not set(words) <= {"proofs", "reductions"} or (self.base / ".github/merger-publisher").exists():
            return {}, same
        for line in lines:
            f = line.split("#")[0].split()
            if len(f) == 3 and f[0] == "same" and f[1] in CHECKER and re.fullmatch(r"[0-9a-f]{40}", f[2]):
                same.add((f[1], f[2]))
            elif (len(f) == 5 and re.fullmatch(r"[1-9][0-9]{0,8}", f[0]) and re.fullmatch(r"[0-9a-f]{40}", f[1])
                  and re.fullmatch(r"[1-9][0-9]{0,18}", f[2]) and re.fullmatch(r"[1-9][0-9]{9}", f[4])
                  and re.fullmatch(r"(" + "|".join(words) + r")/[A-Za-z0-9_.'-]+\.lean", f[3])
                  and self.now < int(f[4]) <= self.now + AGAIN_AGE):
                rows.setdefault((int(f[0]), f[1]), (f[2], f[3]))
        return rows, same

    def blobs(self, *paths):
        """What today's main has at these paths (nothing for a path it does not have)."""
        out = self.git("ls-tree", "HEAD", "--", *paths)
        return {line.split("\t", 1)[1]: line.split()[2] for line in out.splitlines()}

    def held(self, stem):
        """Flagged or settled: as the merger's own hold reads it, and for the problem at its root too."""
        root_id = re.split(r"\.(?:R|H)[0-9]+(?=\.|$)", stem)[0]
        for name in ("open_review.json", "community_review.json"):
            flagged = json.loads((self.base / "content" / name).read_text()).get("flagged") or {}
            if stem in flagged or root_id in flagged:
                return f"flagged in content/{name}"
        for file in (self.base / "data/settled_elsewhere.json", *sorted((self.base / "data/settled_elsewhere").glob("*.json"))):
            entries = json.loads(file.read_text())["entries"]
            if not {stem, root_id}.isdisjoint(entries if isinstance(entries, dict) else {e["id"] for e in entries}):
                return "settled elsewhere"
        entries = json.loads((self.base / "data/status_overrides.json").read_text())["entries"]
        return "settled" if any(e["id"] in (stem, root_id) and e["status"] == "solved" for e in entries) else ""

    def accept(self, pr, head, run, path):
        """The accept itself, from the run's own collected verdicts; None: that run has no such accept."""
        cached = self.dir / f"run-{run}.json"
        if not cached.exists():
            meta = self.api(f"actions/runs/{run}")
            if not meta or not (str(meta["id"]) == run and meta["path"] == ".github/workflows/batch-check.yml"
                                and meta["head_branch"] == "main" and meta["event"] in {"push", "schedule", "workflow_dispatch"}
                                and meta["repository"]["full_name"] == self.repo == (meta["head_repository"] or {}).get("full_name")
                                and meta["status"] == "completed"):
                return None
            found = [a for a in self.api(f"actions/runs/{run}/artifacts?name=bcensus&per_page=100")["artifacts"]
                     if a["name"] == "bcensus" and not a["expired"] and str(a["workflow_run"]["id"]) == run]
            if len(found) != 1:
                return None
            payload = self.api(f"actions/artifacts/{int(found[0]['id'])}/zip", raw=True, limit=30)
            kept = {}
            with zipfile.ZipFile(io.BytesIO(payload or b"")) as archive:
                if archive.getinfo("verdicts.jsonl").file_size > 128 * 1024 * 1024:
                    raise ValueError("oversized verdict file")
                with archive.open("verdicts.jsonl") as source:
                    for line in source:
                        v = json.loads(line)
                        key = f"{v['pr']} {v['head']}"
                        kept[key] = v if key not in kept or v["t"] >= kept[key]["t"] else kept[key]
            tmp = cached.with_suffix(".tmp")
            tmp.write_text(json.dumps(kept))
            tmp.replace(cached)
        v = json.loads(cached.read_text()).get(f"{pr} {head}")
        stem = path.split("/", 1)[1][:-5]
        if (not v or v["verdict"] != "accepted" or v.get("problem") != stem or v.get("checker") is not None
                or not str(v.get("reason", "")).startswith("kernel accepted") or not re.fullmatch(r"[0-9a-f]{40}", str(v.get("merge")))
                or not self.now - AGAIN_AGE < v["t"] <= self.now):
            return None
        return v

    def pinned(self, blob):
        """The Lean and Mathlib pin (data/catalog.json meta.upstreamCommit) of that version of the catalogue."""
        cached = self.dir / f"pin-{blob}"
        if not cached.exists():
            raw = self.api(f"git/blobs/{blob}", raw=True, limit=30)
            pin = json.loads(raw)["meta"]["upstreamCommit"] if raw else ""
            if not re.fullmatch(r"[0-9a-f]{40}", pin):
                raise Unread("the pin")
            cached.write_text(pin)
        return cached.read_text()

    def mains(self, t):
        """Main as the batch checker's own runs of it recorded it (head_sha), from the last run created a job's longest life
        before a verdict of time t to the first created after it: [(created, sha)]. Never GitHub's list of main's commits
        by date: that one gives any commit main can reach, a contributor's own old branch among them."""
        hour = int(t) // 3600 * 3600
        cached = self.dir / f"runs-{hour}.json"
        if not cached.exists():
            day = [time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(hour + d)) for d in (-86400, 86400)]
            got = self.api(f"actions/workflows/batch-check.yml/runs?branch=main&created={day[0]}..{day[1]}&per_page=100")
            if not got or got["total_count"] != len(got["workflow_runs"]):
                raise Unread("the batch checker's runs")
            cached.write_text(json.dumps(sorted(
                (calendar.timegm(time.strptime(r["created_at"], "%Y-%m-%dT%H:%M:%SZ")), r["head_sha"]) for r in got["workflow_runs"]
                if r["path"] == ".github/workflows/batch-check.yml" and r["head_branch"] == "main"
                and r["event"] in {"push", "schedule", "workflow_dispatch"}
                and r["repository"]["full_name"] == self.repo == (r["head_repository"] or {}).get("full_name"))))
        runs = json.loads(cached.read_text())
        before = [r for r in runs if r[0] <= t - AGAIN_RUN_SECONDS]
        after = [r for r in runs if r[0] > t]
        return before and before[-1:] + [r for r in runs if before[-1][0] < r[0] <= t] + after[:1]

    def touched(self, path):
        """The commits that touched a file in the last days: [(time, commit)]. (A commit that is not main's own only adds a
        version to look at.)"""
        cached = self.dir / f"touched-{int(self.now) // 3600}-{path.replace('/', '-')}.json"
        if not cached.exists():
            since = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(self.now - AGAIN_AGE - 2 * 86400))
            got = self.api(f"commits?sha=main&path={path}&since={since}&per_page=100")
            if got is None or len(got) >= 100:
                raise Unread("the checker's history")
            cached.write_text(json.dumps([(calendar.timegm(time.strptime(c["commit"]["committer"]["date"], "%Y-%m-%dT%H:%M:%SZ")), c["sha"])
                                          for c in got]))
        return json.loads(cached.read_text())

    def checker_changed(self, t, same):
        """The first checker file that was not today's at some time a verdict of time t could be judged; "" when none was."""
        today = self.blobs(*CHECKER, PIN)

        def alike(p, blob):
            if not blob or not today.get(p):
                return False
            return blob == today[p] or (p, blob) in same or (p == PIN and self.pinned(blob) == self.pinned(today[p]))

        mains = self.mains(t)
        if not mains:
            return "no run of main before it: its checker is not known"
        for _, sha in mains:
            cached = self.dir / f"main-{sha}.json"
            if not cached.exists():
                files = {}
                for folder in ("tools", "data"):
                    for e in self.api(f"contents/{folder}?ref={sha}") or []:
                        files[e["path"]] = e["sha"]
                cached.write_text(json.dumps({p: files.get(p) for p in (*CHECKER, PIN)}))
            then = json.loads(cached.read_text())
            for p in (*CHECKER, PIN):
                if not alike(p, then.get(p)):
                    return p
        # A version that came and went between two of those runs: every commit that touched the file in that time.
        end = mains[-1][0] if mains[-1][0] > t else self.now
        for p in (*CHECKER, PIN):
            for at, sha in self.touched(p):
                if mains[0][0] - 3600 <= at <= end + 3600:
                    cached = self.dir / f"at-{sha}-{p.replace('/', '-')}"
                    if not cached.exists():
                        cached.write_text((self.api(f"contents/{p}?ref={sha}") or {}).get("sha") or "")
                    if not alike(p, cached.read_text()):
                        return p
        return ""

    def rests_on(self, path):
        """The merged files a submission is checked against: the reductions above it and its root's statement."""
        stem, files = path.split("/", 1)[1][:-5], []
        if path.startswith("reductions/"):
            stem = re.sub(r"\.R[0-9]+$", "", stem)
        while (up := re.fullmatch(r"((.+)\.R[0-9]+)\.H[0-9]+", stem)):
            files.append(f"reductions/{up[1]}.lean")
            stem = up[2]
        return files, f"statements/{stem}.lean"

    def ground_changed(self, path, merge):
        above, statement = self.rests_on(path)
        today = self.blobs(*above, statement)
        cached = self.dir / f"ground-{merge}.json"   # (that commit never changes; a deep file takes more than one pass)
        judged = json.loads(cached.read_text()) if cached.exists() else {}
        for p in (*above, statement):
            if p not in judged:
                judged[p] = (self.api(f"contents/{p}?ref={merge}") or {}).get("sha")
                cached.write_text(json.dumps(judged))
            if judged[p] is None and p == statement and p not in today:
                continue   # (a problem of the pinned upstream project: its statement is the pin's)
            if judged[p] is None or judged[p] != today.get(p):
                return p
        return ""

    def sources(self, heads, merges):
        rows, same = self.control()
        if not rows:
            return
        self.dir.mkdir(parents=True, exist_ok=True)
        # (marks are kept over a hand-over by name only, never their content: the time is in the name)
        given, later = {}, {}
        for name in os.listdir(self.done):
            if m := re.fullmatch(r"(again|later)\.([0-9]+\.[0-9a-f]{40})\.([0-9]{1,11})", name):
                marks = given if m[1] == "again" else later
                marks[m[2]] = str(max(int(m[3]), int(marks.get(m[2], 0))))
        flying, waiting, back, busy = [], [], [], 0
        for (pr, head), (run, path) in sorted(rows.items()):
            if heads.get(pr) != head or pr not in merges or (self.done / f"againcheck.{pr}.{head}").exists():
                continue
            t = given.get(f"{pr}.{head}")
            if t is None:
                waiting.append((pr, head, run, path))
            elif not (self.done / f"b{pr}-{head[:12]}-r{t}.3").exists() and not (self.done / f"pr.{pr}.{head}").exists():
                flying.append((pr, head, run, path))
                busy += self.now - (self.done / f"again.{pr}.{head}.{t}").stat().st_mtime < AGAIN_HOLD
            elif 0 < int(later.get(f"{pr}.{head}", 0)) <= self.now - AGAIN_LATER:
                back.append((pr, head, run, path))   # (after the ones never given: what stopped it can last for days)
        for pr, head, run, path in flying + waiting + back:
            new = (pr, head, run, path) not in flying
            t = given.get(f"{pr}.{head}")
            if new and (busy >= AGAIN_OPEN or self.deadline - time.monotonic() < 3):
                return   # (no time left to read: the rest waits for the next pass)
            cached = self.dir / f"{pr}-{head[:12]}.jsonl"
            if new or not cached.exists():
                if new and (self.blobs(path) or self.held(path.split("/", 1)[1][:-5])):
                    continue
                try:
                    v = self.accept(pr, head, run, path)
                    why = "no such accept in that run" if v is None else self.checker_changed(v["t"], same)
                    why = why or self.ground_changed(path, v["merge"])
                except (Unread, subprocess.TimeoutExpired):
                    continue   # (the next pass; the others are not held up by it)
                if why:
                    if new:   # (never given on an old check: the census lists a head without this mark for a new one)
                        (self.done / f"againcheck.{pr}.{head}").touch()
                        (self.done / f"pr.{pr}.{head}").unlink(missing_ok=True)
                        self.log(f"#{pr} head {head[:12]}: old accept not used ({why}), left to the batch census")
                    continue
                # An id of its own (batch_verdicts.sh: "-r<t>" for a rechecked one), one second after the accept's.
                # Given again: one more second than the last time, so that nothing left of that review is taken for this one.
                v = {**v, "rechecked": True, "t": int(v["t"]) + 1 if t is None else int(t) + new}
                tmp = cached.with_suffix(".tmp")
                tmp.write_text(json.dumps(v) + "\n")
                tmp.replace(cached)
            v = json.loads(cached.read_text())
            vid = f"b{pr}-{head[:12]}-r{v['t']}"
            url = f"https://github.com/{self.repo}/actions/runs/{run}"
            when = datetime.datetime.fromtimestamp(v["t"], datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
            row = "\t".join([vid, head, "3", f"{url}#pr-{pr}-{head[:12]}", when, "success", f"batch #{pr}", "batch"])
            if new:
                if (self.done / f"{vid}.3").exists():
                    continue
                (self.done / f"again.{pr}.{head}.{v['t']}").touch()   # (first: given once, whatever happens next)
                (self.done / f"pr.{pr}.{head}").unlink(missing_ok=True)
                for old in self.done.glob(f"later.{pr}.{head}.*"):   # (last: cut before this, it is only given once more)
                    old.unlink(missing_ok=True)
                self.log(f"#{pr} head {head[:12]}: old accept given again ({path}, run {run})" + (", after a wait" if t else ""))
                busy += 1
            yield cached, url, {row: vid}


def again_sources(root, repo, heads, merges):
    try:
        yield from Again(root, repo).sources(heads, merges)
    except (Unread, OSError, ValueError, KeyError, TypeError, IndexError, zipfile.BadZipFile, subprocess.SubprocessError) as error:
        print(f"batch: old accepts deferred ({type(error).__name__}: {error})", file=sys.stderr)


def historical_sources(root, repo, floor, heads, merges):
    yield from again_sources(root, repo, heads, merges)
    if not (root / "restored-queue.tsv").is_file() or (root / "budget_low").exists():
        return
    runs = recovery_runs(root / "base/.github/merger-batch-recovery")
    if not runs:
        return
    restored = checkpoint_rows(root / "restored-queue.tsv", repo, floor, runs)
    deadline = time.monotonic() + HISTORICAL_SECONDS
    unread_runs = []
    for run in runs:
        pending = {line: vid for line, (vid, pr, head) in restored[run].items()
                   if heads.get(pr) == head and pr in merges and not (root / "done" / f"pr.{pr}.{head}").exists()}
        if not pending:
            continue
        directory = root / "batchv" / "historical" / run
        base = f"https://github.com/{repo}/actions/runs/{run}"
        for cached in sorted(directory.glob("*.jsonl")):
            if cached.stat().st_size:
                yield cached, base, pending
        if all((root / "batch" / vid / "verdict.json").is_file() for vid in pending.values()):
            continue
        unread_runs.append((directory, base, pending, {vid for vid, _, _ in restored[run].values()}, runs[run]))
    yield from fetch_historical_sources(root, repo, unread_runs, deadline)


def last_attempt(marker):
    try:
        return marker.stat().st_mtime
    except FileNotFoundError:
        return 0


def fetch_historical_sources(root, repo, inventory_entries, deadline):
    # Cached output is published before doing any network work. Runs take turns by their last poll, so a missing
    # inventory or slow listing cannot starve its peers. Each pass reads shards until its time is spent: at 4 shards of
    # one run a pass, a cold runner needed about 3 hours for the 7 recovered runs of 64 shards each, and started again
    # from nothing on the next runner, while their saved rows waited (30 Nov: 195 open PRs of 29 Nov, 0 tries an hour).
    for entry in sorted(inventory_entries, key=lambda item: last_attempt(item[0] / "last_poll")):
        if deadline - time.monotonic() < HISTORICAL_RESERVE:
            return
        yield from fetch_historical_run(root, repo, entry, deadline)


def fetch_historical_run(root, repo, entry, deadline):
    directory, base, pending, wanted, expiry = entry
    run = directory.name
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "last_poll").touch()

    def api(endpoint):
        remaining = min(8, deadline - time.monotonic())
        if remaining <= 0 or time.time() >= expiry or (root / "budget_low").exists():
            raise TimeoutError("historical batch read deferred")
        return subprocess.check_output(["bash", "-c", 'gh "$@"', "_", "api", f"repos/{repo}/actions/{endpoint}"],
                                       timeout=remaining)

    listing = directory / "inventory"
    if not listing.exists():
        artifacts = inventory(repo, run, lambda endpoint: json.loads(api(endpoint)))
        if not artifacts:
            return
        tmp = directory / "inventory.tmp"
        tmp.write_text("\n".join(map(str, artifacts)) + "\n")
        tmp.replace(listing)
    # A PR missing from this poll's refs can become mergeable at its original
    # head later. Cache against the frozen handover, then recheck live eligibility.
    unread = [aid for aid in listing.read_text().splitlines() if aid.isdigit() and not (directory / f"{aid}.jsonl").exists()]
    # A deleted artifact must not prevent the remaining shards from being read.

    attempts = {aid: last_attempt(directory / f"{aid}.attempt") for aid in unread}
    ready = sorted((aid for aid in unread if attempts[aid] < time.time() - 600), key=attempts.get)
    for aid in ready:
        if deadline - time.monotonic() < HISTORICAL_RESERVE:
            return
        (directory / f"{aid}.attempt").touch()
        payload = api(f"artifacts/{aid}/zip")
        with zipfile.ZipFile(io.BytesIO(payload)) as archive:
            records = archive.getinfo("verdicts.jsonl")
            if records.file_size > 128 * 1024 * 1024:
                raise ValueError("oversized shard verdict file")
            kept = []
            with archive.open(records) as source:
                for line in source:
                    try:
                        v = json.loads(line)
                        vid = f"b{int(v['pr'])}-{v['head'][:12]}"
                        if v.get("rechecked") is True:
                            vid += f"-r{int(v['t'])}"
                    except (KeyError, TypeError, ValueError):
                        continue
                    if vid in wanted:
                        kept.append(line)
        # Record a successful empty read too. On a failed download the next
        # poll retries it. Only the confirmed records from this run are cached.
        dest = directory / f"{aid}.jsonl"
        tmp = dest.with_suffix(".tmp")
        tmp.write_bytes(b"".join(kept))
        tmp.replace(dest)
        if kept:
            yield dest, base, pending


def recovery_report(checkpoint, refs, repo, floor):
    """Count checkpoint rows still eligible for historical lookup, before checking the original artifacts."""
    heads, merges = {}, set()
    pattern = re.compile(r"([0-9a-f]{40})\trefs/pull/([1-9][0-9]*)/(head|merge)")
    with refs.open() as lines:
        for line in lines:
            ref = pattern.fullmatch(line.rstrip("\n"))
            if ref:
                sha, number, kind = ref.groups()
                if kind == "head":
                    heads[int(number)] = sha
                else:
                    merges.add(int(number))
    if not heads:
        raise ValueError("no pull request head refs in the supplied listing")
    with (checkpoint / "done.list").open() as lines:
        done = {line.rstrip("\n") for line in lines}
    counts = []
    for run, rows in checkpoint_rows(checkpoint / "queue.tsv", repo, floor).items():
        eligible = accepted = 0
        for row, (vid, pr, head) in rows.items():
            if (heads.get(pr) != head or pr not in merges or vid + ".3" in done or f"pr.{pr}.{head}" in done):
                continue
            eligible += 1
            accepted += row.split("\t")[5] == "success"
        counts.append((run, len(rows), eligible, accepted))
    return sorted(counts, key=lambda item: (-item[2], int(item[0])))


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description="Inspect and preserve historical batch targets in a local checkpoint.")
    parser.add_argument("checkpoint", type=Path, help="directory containing queue.tsv and done.list from the same commit")
    parser.add_argument("--repo", required=True, help="owner/repository from the original Actions links")
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--refs", type=Path, help="git ls-remote listing of refs/pull/*/head and refs/pull/*/merge")
    action.add_argument("--carry-from", type=Path, help="merger directory with the previously restored queue")
    parser.add_argument("--floor", type=int, help="Unix timestamp below which a verdict needs recovery for the report")
    args = parser.parse_args()
    if args.refs is not None and args.floor is None:
        parser.error("--refs requires --floor")
    try:
        if args.carry_from is not None:
            carry_recovery_rows(args.carry_from, args.checkpoint, args.repo)
        else:
            rows = recovery_report(args.checkpoint, args.refs, args.repo, args.floor)
            print("run", "checkpoint_rows", "eligible_rows", "accepted_rows", sep="\t")
            for row in rows:
                print(*row, sep="\t")
    except (OSError, ValueError, OverflowError) as error:
        parser.error(str(error))
