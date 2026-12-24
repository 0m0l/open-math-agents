"""Opt-in main and blocker batch-map reader; paged commit lists supply verified commit history.

Verified commits and tip control trees live in a one-way read store, never the Git clone.
The only blob read is the exact opt-in switch. Blockers reuse Bring to verify
complete history path unions. No lazy fetch or shallow ancestry.
"""
import email.utils
import fcntl
import importlib.util
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import time
import urllib.parse

# Also works under python -I, without adding the checkout to sys.path.
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("api_objects", Path(__file__).resolve().parent.parent / "tools/api_objects.py")
obj = importlib.util.module_from_spec(spec)
spec.loader.exec_module(obj)


def log(message):
    print(f"batch map REST main: {message}", file=sys.stderr)


def oid(value):
    if not isinstance(value, str) or not obj.OID.fullmatch(value):
        raise obj.NoAnswer("object id")
    return value


def save(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        f.write(data)
    os.replace(f.name, path)


def blocker_entry(path, wanted):
    """Read the complete cache before either presence or absence is usable."""
    rows = path.read_bytes().split(b"\n")
    header = re.fullmatch(rb"oma-rest-recheck 2 ([0-9a-f]{40}) ([0-9a-f]{40}) ([0-9a-f]{40}) (0|[1-9][0-9]*)", rows[0])
    if (header is None or len(rows) != int(header[4]) + 3 or
            rows[-2:] != [b"oma-rest-recheck end", b""]):
        raise obj.NoAnswer("blocker cache incomplete")
    paths = rows[1:-2]
    if paths != sorted(set(paths)) or any(not p or b"\t" in p or b"\0" in p for p in paths):
        raise obj.NoAnswer("blocker cache paths")
    return *(value.decode() for value in header.group(1, 2, 3)), int(os.fsencode(wanted) not in paths)


class Reader(obj.Api):
    def __init__(self, directory, cache, seconds, job=None):
        super().__init__(os.environ["REPO"], seconds)
        until = int(os.environ.get("BATCH_MAP_REST_MAIN_UNTIL", "0"))
        if until > 0:
            self.end = min(self.end, time.monotonic() + until - time.time() - 5)
        self.directory, self.cache = directory, cache
        self.off_path = (job if job is not None else cache) / "off"
        self.floor = obj.number("BATCH_MAP_REST_MAIN_FLOOR", 4000)
        self.cap = min(60, obj.number("BATCH_MAP_REST_MAIN_HOUR", 60))
        self.pass_cap = min(40, obj.number("BATCH_MAP_REST_MAIN_CALLS", 40))
        self.history_cap = min(1000, obj.number("BATCH_MAP_REST_MAIN_HISTORY_MAX", 1000))
        self.history_used = 0
        self.window = 3600
        # All lanes share 60 calls/hour per repository and runner generation;
        # replacement runners get fresh local allocations.
        # The installation-wide X-RateLimit-Remaining floor (default 4000) bounds them,
        # not durable cross-runner accounting in this local file.
        # 611 commits behind: seven list pages, one ancestry preflight, and at most five tip/control
        # calls (including a missing ON blob), i.e. <=13. At the 1000-commit
        # ceiling: <=16. The existing 40/pass and 60/runner/hour need no increase.
        budget = Path(os.environ.get("BATCH_MAP_REST_MAIN_BUDGET_DIR", f"/tmp/oma-batch-map-rest-main-{os.getuid()}"))
        runner = os.environ.get("RUNNER_NAME") or os.uname().nodename
        budget = budget / urllib.parse.quote(self.repository.lower(), safe="") / urllib.parse.quote(runner, safe="")
        budget.mkdir(parents=True, exist_ok=True)
        self.state_path = budget / "budget.json"
        self.state = {}
        self.token = os.environ.get("GITHUB_TOKEN", "")
        other = os.environ.get("GH_TOKEN", "")
        personal = lambda t: t.startswith(("ghp_", "github_pat_", "gho_", "ghu_"))
        if not self.token.startswith("ghs_"):
            kind = "PAT/OAuth" if personal(self.token or other) else "App/unknown"
            log(f"no lane Actions token; {kind} credential ignored, no token used")
            raise obj.NoAnswer("lane token unavailable")
        if not re.fullmatch(r"[A-Za-z0-9_.=-]+", self.token):
            raise obj.NoAnswer("token format")
        log("using lane GITHUB_TOKEN (Actions/App installation credential); GH_TOKEN ignored")

    def load_budget(self):
        try:
            self.state = json.loads(self.state_path.read_text())
        except FileNotFoundError:
            self.state = {}
        # Malformed budget state is not a fresh allowance.
        if not isinstance(self.state, dict):
            raise obj.NoAnswer("budget state")
        failures = self.state.get("failures", 0)
        if type(failures) is not int or failures < 0:
            raise obj.NoAnswer("budget failures")
        now = time.time()
        # Rolling hour: a boundary must not permit two runner allocations at once.
        calls = self.state.get("calls")
        if calls is None:
            calls = [now] * self.state.get("used", 0) if now < self.state.get("window_started", 0) + self.window else []
        if not isinstance(calls, list) or any(not isinstance(at, (float, int)) for at in calls):
            raise obj.NoAnswer("budget calls")
        self.state["calls"] = [at for at in calls if at > now - self.window]
        self.state["used"] = len(self.state["calls"])
        self.state.pop("window_started", None)
        self.state.pop("rounds", None)

    def persist(self):
        save(self.state_path, json.dumps(self.state).encode())

    def backoff(self, base, floor=0):
        # n is the number of preceding consecutive failures (first delay: base).
        # Bound the exponent as well as the delay, even after a long outage.
        n = self.state.get("failures", 0)
        delay = min(1800, base * 2 ** min(n, 9)) * random.uniform(0.5, 1.0)
        self.state["failures"] = n + 1
        # Server deadlines are floors, applied AFTER capping/jittering our delay.
        self.state["wait_until"] = max(self.state.get("wait_until", 0), time.time() + delay, floor)
        self.persist()

    def get(self, path):
        # One runner budget, including independent checkouts on this runner.
        with open(self.state_path.with_suffix(".lock"), "a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            self.load_budget()
            return self.request(path)

    def request(self, path):
        now = time.time()
        used = self.state.get("used", 0)
        if self.made >= self.pass_cap or used >= self.cap or self.end - time.monotonic() < 1:
            raise obj.NoAnswer("window call/time cap")
        if now < self.state.get("wait_until", 0):
            raise obj.NoAnswer("Retry-After/rate reset pending")
        if "reset" in self.state and now >= self.state["reset"]:
            self.state.pop("remaining", None)
            self.state.pop("reset", None)
        if self.state.get("remaining", self.floor + 1) <= self.floor:
            raise obj.NoAnswer("rate floor")
        self.state["used"] = used + 1
        self.state["calls"].append(now)
        # Charge before curl: a lost response or killed Python process cannot
        # spend the same last call above the floor again. Headers may refresh it.
        if "remaining" in self.state:
            self.state["remaining"] -= 1
        self.persist()  # reservation survives an interrupted curl
        self.made += 1
        with tempfile.TemporaryDirectory(dir=self.cache) as tmp:
            headers, body = Path(tmp) / "headers", Path(tmp) / "body"
            config = f'header = "Authorization: Bearer {self.token}"\n'
            config += 'header = "Accept: application/vnd.github+json"\nheader = "X-GitHub-Api-Version: 2022-11-28"\n'
            # -q FIRST disables curlrc. No -L: even a same-host redirect is unread.
            try:
                result = subprocess.run(["curl", "-q", "--silent", "--show-error", "--proto", "=https",
                                         "--max-time", str(min(20, max(1, int(self.end - time.monotonic())))),
                                         "--dump-header", str(headers), "--output", str(body), "-K", "-",
                                         f"https://api.github.com/repos/{self.repository}/{path}"],
                                        input=config.encode(), capture_output=True, timeout=25)
            except (OSError, subprocess.SubprocessError):
                # A timeout may still leave rate headers. Honour them before
                # recording the transport failure and stopping this pass.
                result = None
            now = time.time()
            raw = headers.read_bytes().replace(b"\r\n", b"\n") if headers.exists() else b""
            blocks = [b for b in raw.split(b"\n\n") if b.startswith(b"HTTP/")]
            head = blocks[-1] if blocks else b""
            status = re.match(rb"HTTP/\S+ ([0-9]{3})", head)
            code = int(status[1]) if status else 0
            fields = {}
            for line in head.splitlines()[1:]:
                key, sep, value = line.partition(b":")
                if sep:
                    fields[key.lower()] = value.strip().decode("ascii", "replace")
            # Always parse headers, including curl failures and 403/429 responses.
            for header, key in (("x-ratelimit-remaining", "remaining"), ("x-ratelimit-reset", "reset")):
                value = fields.get(header.encode(), "")
                if value.isdigit():
                    self.state[key] = int(value)
            retry = fields.get(b"retry-after", "")
            delay = int(retry) if retry.isdigit() else 0
            if retry and not retry.isdigit():
                try:
                    delay = max(0, email.utils.parsedate_to_datetime(retry).timestamp() - now)
                except (ValueError, TypeError, OverflowError):
                    delay = 60
            rate_headers = all(fields.get(k, "").isdigit() for k in (b"x-ratelimit-remaining", b"x-ratelimit-reset"))
            transport_failed = result is None or result.returncode != 0
            if code in (403, 429) or code >= 500 or transport_failed or not rate_headers or delay:
                base = 60 if code in (403, 429) or (code < 500 and not transport_failed) else 5
                # The window's reset is a floor only once its quota is spent: a 5xx or a
                # secondary-limit refusal with quota left backs off exponentially instead.
                reset = fields.get(b"x-ratelimit-reset", "")
                left = fields.get(b"x-ratelimit-remaining", "")
                spent = left.isdigit() and int(left) <= self.floor
                self.backoff(base, max(now + delay, int(reset) if spent and reset.isdigit() else 0))
            else:
                self.persist()
            log(f"HTTP {code}; remaining={self.state.get('remaining', '?')} reset={self.state.get('reset', '?')} retry-after={int(delay)}s")
            if not rate_headers:
                # Keep the conservative remaining estimate and this call's debit,
                # rather than burning the whole window on one transient failure.
                raise obj.NoAnswer("rate headers unread")
            if self.state["remaining"] < self.floor:
                raise obj.NoAnswer("rate floor")
            if transport_failed or code != 200 or delay:
                raise obj.NoAnswer("HTTP response unread")
            answer = json.loads(body.read_bytes())
            self.state["failures"] = 0
            self.state.pop("wait_until", None)
            self.persist()
        return answer

    def commit(self, head):
        oid(head)
        try:
            data = obj.git(self.directory, "cat-file", "commit", head)
            if obj.oid_of("commit", data) != head:
                raise obj.NoAnswer("commit id")
        except subprocess.SubprocessError:
            said = self.get(f"git/commits/{head}")
            if said["sha"] != head:
                raise obj.NoAnswer("commit id")
            data = obj.commit_bytes(head, said, said["parents"])
        tree = oid(data.splitlines()[0].decode().removeprefix("tree "))
        parents = [oid(line[7:].decode()) for line in data.partition(b"\n\n")[0].splitlines() if line.startswith(b"parent ")]
        return data, tree, parents

    def tree(self, root):
        """Verify one non-recursive tree. Never descend into proofs or history trees."""
        oid(root)
        try:
            data = obj.git(self.directory, "cat-file", "tree", root)
            if obj.oid_of("tree", data) != root:
                raise obj.NoAnswer("tree id")
            return
        except subprocess.SubprocessError:
            pass
        said = self.get(f"git/trees/{root}")
        if said["sha"] != root or said.get("truncated") is not False:
            raise obj.NoAnswer("tree incomplete")
        entries = []
        for row in said["tree"]:
            path = row["path"]
            if not isinstance(path, str) or path in ("", ".", "..") or "/" in path or "\0" in path:
                raise obj.NoAnswer("tree path")
            mode, kind, sha = row["mode"], row["type"], oid(row["sha"])
            if (mode, kind) not in (("040000", "tree"), ("100644", "blob"), ("100755", "blob"), ("120000", "blob"), ("160000", "commit")):
                raise obj.NoAnswer("tree mode")
            entries.append(f"{mode} {kind} {sha}\t{path}\0".encode())
        rebuilt = obj.git(self.directory, "mktree", "--missing", "-z", data=b"".join(entries)).decode().strip()
        if rebuilt != root:
            raise obj.NoAnswer("tree id")

    def controls(self, tree):
        # Both controls share .github: at most one tree read per path level.
        self.tree(tree)
        row = obj.git(self.directory, "ls-tree", tree, "--", ".github").decode().split()
        if not row or (len(row) == 4 and row[:2] != ["040000", "tree"]):
            return []  # verified absence of the switch is OFF too
        if len(row) != 4 or row[:2] != ["040000", "tree"]:
            raise obj.NoAnswer("control directory")
        self.tree(oid(row[2]))
        rows = obj.git(self.directory, "ls-tree", row[2], "--", "batch-map-rest-main", "lanes-rest-off").decode().splitlines()
        return [line.split() for line in rows]

    def complete(self, head):
        # Ignore shallow boundaries; no tree/blob reads and no lazy fetch.
        obj.git(self.directory, "--shallow-file", "", "rev-list", "--count", oid(head))

    def have(self, source):
        """Newest complete, locally known main; never a REST merge-base answer."""
        candidates = []
        for directory, ref in ((source, os.environ.get("BATCH_MAIN_REF", "refs/batch/main")),
                               (source, "refs/remotes/origin/main"),
                               (self.directory, "refs/oma/main-rest")):
            try:
                head = oid(obj.git(directory, "rev-parse", "--verify", ref + "^{commit}").decode().strip())
            except subprocess.SubprocessError:
                continue
            self.complete(head)
            if head not in candidates:
                candidates.append(head)
        known = self.cache / "known-main"
        if known.exists():
            head = oid(known.read_text().strip())
            self.complete(head)
            if head not in candidates:
                candidates.append(head)
        if not candidates:
            raise obj.NoAnswer("no complete local main")
        newest = candidates[0]
        for head in candidates[1:]:
            try:
                obj.git(self.directory, "merge-base", "--is-ancestor", newest, head)
                newest = head
            except subprocess.CalledProcessError as error:
                if error.returncode != 1:
                    raise
        for head in candidates:
            obj.git(self.directory, "merge-base", "--is-ancestor", head, newest)
        return newest

    def history(self, source, head):
        """Rebuild commit-list pages, then prove the entire parent graph locally.

        Compare is only a one-call rejection preflight: its 250-commit cap cannot
        supply history. No comparison ancestry claim authorizes acceptance.
        Missing signature/extra-header bytes in a list payload fail closed when
        the commit cannot be rebuilt; never store its unverified parent links.
        """
        have = self.have(source)
        try:
            self.complete(head)
        except subprocess.SubprocessError:
            # Reject behind/divergent/unconnected tips before spending calls on
            # history pages. The final graph and ancestor checks below must still
            # prove this claim from verified objects, without trusting metadata.
            said = self.get(f"compare/{have}...{head}?per_page=1&page=1")
            if (said.get("status") != "ahead" or
                    said.get("merge_base_commit", {}).get("sha") != have):
                raise obj.NoAnswer("main does not connect to local main")
            seen, page = set(), 1
            while True:
                if time.monotonic() >= self.end:
                    raise obj.NoAnswer("history time cap")
                rows = self.get(f"commits?sha={head}&per_page=100&page={page}")
                if not isinstance(rows, list) or not 0 < len(rows) <= 100:
                    raise obj.NoAnswer("history page incomplete")
                for row in rows:
                    current = oid(row["sha"])
                    if current in seen:
                        raise obj.NoAnswer("duplicate history commit")
                    if self.history_used >= self.history_cap:
                        raise obj.NoAnswer("history cap")
                    for parent in row["parents"]:
                        oid(parent["sha"])
                    data = obj.commit_bytes(current, row["commit"], row["parents"])
                    obj.store(self.directory, "commit", data, current)
                    seen.add(current)
                    self.history_used += 1
                    # The last page can include old local history. Stop as soon
                    # as the complete graph is available, even within that page.
                    if current == have or row is rows[-1]:
                        try:
                            self.complete(head)
                        except subprocess.SubprocessError:
                            pass
                        else:
                            break
                try:
                    self.complete(head)
                    break
                except subprocess.SubprocessError:
                    if len(rows) < 100 or self.history_used >= self.history_cap:
                        raise obj.NoAnswer("history incomplete/cap")
                page += 1
        # Neither a fully local nor a reconstructed remote tip may move backwards
        # or diverge from a main this runner has already observed.
        obj.git(self.directory, "merge-base", "--is-ancestor", have, head)

    def open_store(self):
        if self.off_path.exists():
            raise obj.NoAnswer("main REST disabled for this job")
        source = self.directory
        if obj.git(source, "rev-parse", "--is-shallow-repository").strip() != b"false":
            raise obj.NoAnswer("shallow main ancestry")
        self.directory = str(self.cache / "read.git")
        ready = Path(self.directory) / "oma-ready"
        obj.git(self.directory, "init", "-q", "--bare", "--template=")
        objects = obj.git(source, "rev-parse", "--path-format=absolute", "--git-path", "objects").decode().strip()
        save(Path(self.directory) / "objects/info/alternates", (objects + "\n").encode())
        # Consumers must not select a half-initialized store after a killed init.
        save(ready, (objects + "\n").encode())
        return source

    def open_blocker_store(self):
        self.open_store()
        # One-way alternates: blockers can see main, but a later map must never
        # mistake tree-free blocker commits for heads already read from Git.
        objects = str(Path(self.directory) / "objects")
        self.directory = str(self.cache / "blocker.git")
        obj.git(self.directory, "init", "-q", "--bare", "--template=")
        save(Path(self.directory) / "objects/info/alternates", (objects + "\n").encode())
        save(Path(self.directory) / "oma-ready", (objects + "\n").encode())

    def control_tip(self):
        """One bounded remote control probe; OFF latches before any history reads."""
        said = self.get("git/ref/heads/main")
        if said["object"]["type"] != "commit":
            raise obj.NoAnswer("main ref")
        head = oid(said["object"]["sha"])
        # Probe the tip's controls FIRST, before walking any parent history. A
        # verified OFF/kill-file/absence latches for the job, even if the tip's
        # parents are unavailable. See _bop_main_control's accepted freshness bound.
        data, tree, _ = self.commit(head)
        obj.store(self.directory, "commit", data, head)
        controls = self.controls(tree)
        switch = next((row for row in controls if row[-1] == "batch-map-rest-main"), [])
        if (any(row[-1] == "lanes-rest-off" for row in controls) or
                len(switch) != 4 or switch[0] not in ("100644", "100755") or
                switch[1] != "blob" or switch[2] != obj.oid_of("blob", b"on\n")):
            save(self.off_path, (head + "\n").encode())
            raise obj.NoAnswer("main REST disabled for this job")
        try:
            data = obj.git(self.directory, "cat-file", "blob", oid(switch[2]))
        except subprocess.SubprocessError:
            data = self.blob(oid(switch[2]))
        if data != b"on\n" or obj.oid_of("blob", data) != switch[2]:
            raise obj.NoAnswer("main switch")
        obj.store(self.directory, "blob", data, switch[2])
        return head

    def main(self):
        source = self.open_store()
        head = self.control_tip()
        self.history(source, head)
        try:
            previous = obj.git(self.directory, "rev-parse", "--verify", "refs/oma/main-rest").decode().strip()
        except subprocess.SubprocessError:
            previous = None
        if previous:
            # Do not move the observed main backwards, or accept a rewritten history.
            obj.git(self.directory, "merge-base", "--is-ancestor", previous, head)
        obj.git(self.directory, "update-ref", "refs/oma/main-rest", head)
        log(f"main {head[:12]} verified for readers; Git refs unchanged")
        return head


    def blocker(self, main, number, destination):
        # Use the lane reader's verified reconstruction with this reader's
        # token, call budget and backoff. Never import objects into the fetch clone.
        sys.modules["api_objects"] = obj
        spec = importlib.util.spec_from_file_location(
            "api_commits", Path(__file__).resolve().parent.parent / "tools/api_commits.py")
        heads = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(heads)
        if not re.fullmatch(r"[1-9][0-9]*", number):
            raise obj.NoAnswer("pull number")
        self.complete(main)
        head = heads.tip(self, f"pull/{number}/head")
        with tempfile.TemporaryDirectory(dir=self.cache) as stage:
            bring = heads.Bring(self, self.directory, stage)
            base, paths = bring.map_paths(main, head)
            # Cache reuse proves identity/ancestry again without another REST read.
            for commit in bring.git("rev-list", f"{main}..{head}").decode().split():
                obj.store(self.directory, "commit", bring.git("cat-file", "commit", commit), commit)
            identity = f"oma-rest-recheck 2 {head} {main} {base} {len(paths)}\n"
            save(Path(destination), (identity + "".join(p + "\n" for p in paths) + "oma-rest-recheck end\n").encode())


def run(args):
    directory, seconds, *rest = args
    os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"
    # Fixed per-clone read store; it borrows Git objects, never the reverse.
    cache = Path(directory) / "oma-map-rest-main"
    cache.mkdir(parents=True, exist_ok=True)
    job = Path(rest[0]) if rest else cache
    blocker = rest[1:]
    if blocker and len(blocker) != 3:
        raise obj.NoAnswer("blocker arguments")
    job.mkdir(parents=True, exist_ok=True)
    api = None
    # Serialize the job's probes, including callers with different WS stores,
    # and retain the per-store lock for any readers with a different job context.
    with open(job / "job.lock", "a") as job_lock, open(cache / "lock", "a") as lock:
        fcntl.flock(job_lock, fcntl.LOCK_EX)
        fcntl.flock(lock, fcntl.LOCK_EX)
        try:
            api = Reader(directory, cache, int(seconds), job)
            if blocker:
                number, main, destination = blocker
                api.open_blocker_store()
                count_path = Path(destination).with_suffix(".count")
                used = int(count_path.read_text()) if count_path.exists() else 0
                if not 0 <= used < 3:
                    raise obj.NoAnswer("map blocker cap")
                save(count_path, str(used + 1).encode())
                controls = Path(destination).with_suffix(".controls")
                if not controls.exists():
                    # Failed probes are also remembered for this map. A verified
                    # OFF uses main's job latch, including across WS checkouts.
                    save(controls, b"unread\n")
                    save(controls, (api.control_tip() + "\n").encode())
                oid(controls.read_text().strip())
                api.blocker(main, number, destination)
            else:
                main = api.main()
            print(main)
        finally:
            if api:
                log(f"calls={api.made}/{api.pass_cap}; hour used={api.state.get('used', 0)}/{api.cap}")
    return 0


if __name__ == "__main__":
    try:
        if sys.argv[1:2] == ["--blocker-entry"]:
            print(*blocker_entry(Path(sys.argv[2]), sys.argv[3]))
            sys.exit(0)
        sys.exit(run(sys.argv[1:]))
    except obj.BAD + (RecursionError,):
        if sys.argv[1:2] == ["--blocker-entry"]:
            sys.exit(2)
        log("main read incomplete; original Git fallback retained")
        sys.exit(1)
