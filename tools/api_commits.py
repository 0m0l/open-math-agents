"""main's files as they are now, and a pull request's commits, for a clone that has an older main, through GitHub's REST
API, not Git.

  api_commits.py take <git dir> <pull request> <head> <seconds> < "<a main this clone has>" lines
      (or "<a main> <a commit here with its files>": what an earlier run made)
      the folders of main's tip, and the head with its commits, their folders and its files, into <git dir>.
      Prints "<main's tip> <its top folder> <the main started from> <head>".
  api_commits.py main <git dir> <seconds> < the same lines
      the folders of main's tip alone. Prints the first three.
  api_commits.py head <git dir> <pull request> <seconds>
      its head now, printed.
  api_commits.py blobs <git dir> <seconds> < "<blob>\t<commit>\t<path>" lines
      files, each at <path> in <commit>. Prints how many were read; exit 1 when one was not.

main's tip comes as a folder, never as a commit: the commits since the main that is here would come without their
folders (GitHub lists a comparison's files for its last commit only), and Git takes a commit that is here for one that is
whole, folders and history, in every later read. So the caller makes a commit of its own of that folder. For the same reason a head
is taken only from commits that this clone has: one that starts from a newer main is no answer, and Git's.

All or nothing, in one pack that Git reads whole, and no ref is written. Every object is kept only when its Git id is
the one asked for (tools/api_objects.py). The folders are not read: they are made again from a commit that is here and
the list of files changed since, and the id of the folder at the top, which the commit's own id covers, says whether
that list was right and whole. So an answer that is wrong, cut or late is no answer.

Limits: OMA_LANE_CALLS (60) calls a run, OMA_LANE_HOUR (300) an hour for everything that shares OMA_LANE_NOTES, none
once fewer than OMA_API_OBJECT_FLOOR are left in the token's hour, OMA_LANE_RAW (60) files a run from the raw host, which
is not counted in that hour. What GitHub says to wait (Retry-After, the limit's reset) holds for all of them.
"""
import fcntl
import http.client
import json
import os
import re
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from api_objects import (  # noqa: E402
    BAD, FILES, OID, ZERO, Api, NoAnswer, added, commit_bytes, git, missing, number, oid_of, store)

NOTES = os.environ.get("OMA_LANE_NOTES", "")
PAGES = 25   # of 100 commits: a main further away is left to Git
LEAN = ("proofs/", "reductions/", "statements/")   # (never run, and far too large to list)
STEPS = 24   # comparisons on the way to main, 300 files each at most
COMMITS = 12   # of one pull request


def note(name):
    return os.path.join(NOTES, name) if NOTES else ""


def noted(name):
    try:
        with open(note(name), encoding="ascii") as text:
            return min(int(text.read(20)), int(time.time()) + 3600)
    except (OSError, ValueError):
        return 0


class Lane(Api):
    """The calls of one run, within the hour's calls of the whole job."""
    def __init__(self, repository, seconds, **ask):
        super().__init__(repository, seconds, **ask)
        self.left, self.hour = number("OMA_LANE_CALLS", 60), number("OMA_LANE_HOUR", 300)
        self.raw_left, self.raw_missed = number("OMA_LANE_RAW", 60), 0

    def take(self):
        seconds = super().take()
        if NOTES:
            with open(note("calls"), "a+", encoding="ascii") as text:
                fcntl.flock(text, fcntl.LOCK_EX)
                text.seek(0)
                now = int(time.time())
                calls = [c for c in text.read().split() if c.isdigit() and now - 3600 < int(c) <= now]
                if len(calls) >= self.hour:
                    raise NoAnswer("the hour's calls are made")
                text.seek(0)
                text.truncate()
                text.write("".join(c + "\n" for c in [*calls, str(now)]))
        return seconds

    def raw(self, oid, commit, path):
        """The file from GitHub's raw host, or None. A refusal ends these reads, for the time that GitHub gives."""
        with self.lock:
            if self.raw_left <= 0 or self.raw_missed >= 3 or noted("raw-wait") > time.time():
                return None
            self.raw_left -= 1
        seconds = self.end - time.monotonic()
        if seconds < 1:
            return None
        url = "/".join((os.environ.get("OMA_RAW_URL") or "https://raw.githubusercontent.com", self.repository, commit,
                        urllib.parse.quote(path)))
        try:
            request = urllib.request.Request(url, headers={"User-Agent": "api-commits"})   # (and no token)
            with urllib.request.urlopen(request, timeout=min(20, seconds)) as answer:
                data = answer.read()
            if oid_of("blob", data) == oid:
                return data
        except urllib.error.HTTPError as error:
            if error.code in (403, 429, 503):
                wait = error.headers.get("Retry-After") or ""
                self.raw_missed = 3
                if NOTES:
                    with open(note("raw-wait"), "w", encoding="ascii") as text:
                        text.write(str(int(time.time()) + min(int(wait) if wait.isdigit() else 300, 3600)))
        except (OSError, http.client.HTTPException, ValueError):
            pass
        with self.lock:
            self.raw_missed += 1
        return None


def whole(directory, commit):
    """The commit is here with every folder it has."""
    try:
        git(directory, "ls-tree", "-r", "-d", commit)
        return True
    except BAD:
        return False


def is_ancestor(directory, old, new):
    try:
        git(directory, "merge-base", "--is-ancestor", old, new)
        return True
    except BAD:
        return False


class Bring:
    """New commits for <git dir>, made in a directory of their own: nothing is in <git dir> before end()."""
    def __init__(self, api, directory, stage):
        self.api, self.directory, self.stage = api, os.path.abspath(directory), stage
        if any(c in self.directory for c in ':"\n'):
            raise NoAnswer("path")
        git(stage, "init", "-q", "--bare", "--template=")
        self.env = {"GIT_ALTERNATE_OBJECT_DIRECTORIES": f"{self.directory}/objects", "GIT_INDEX_FILE": f"{stage}/index"}
        self.root, self.first = {}, {}   # commit -> the id of its top folder, its first parent (main's: not in <stage>)
        self.lists = {}   # folder -> its rows

    def git(self, *args, data=None):
        return git(self.stage, *args, data=data, env=self.env)

    def here(self, commit):
        return not missing(self.stage, [commit], self.env)

    def parent(self, commit):
        if commit not in self.first:
            data = self.git("cat-file", "commit", commit).decode("utf-8", "surrogateescape").split("\n\n")[0]
            self.first[commit] = next((line[7:] for line in data.split("\n") if line.startswith("parent ")), None)
        return self.first[commit]

    def compare(self, base, head):
        """GitHub's comparison, with every commit of it: none is taken without its parents."""
        said = self.api.get(f"compare/{base}...{head}?per_page=100")
        commits = self.rows(base, head, said, 1)
        known = set()
        for row in commits:
            oid, parents = row["sha"], [p["sha"] for p in row["parents"]]
            if not OID.fullmatch(oid) or any(p not in known and not self.here(p) for p in parents):
                raise NoAnswer("history")
            known.add(oid)
            data = commit_bytes(oid, row["commit"], row["parents"])
            store(self.stage, "commit", data, oid, self.env)
            self.root[oid], self.first[oid] = data[5:45].decode(), parents[0] if parents else None
        if not self.here(head):
            raise NoAnswer("commit")
        said["commits_all"] = commits
        return said

    def folders(self, base, head, files):
        """head's folders, from those of base and the files changed since."""
        changed, gone = {}, set()
        for row in files:
            if row["status"] == "removed":
                gone.add(row["filename"])
            else:
                changed[row["filename"]] = row["sha"]
                if row["status"] == "renamed":
                    gone.add(row["previous_filename"])
        if any(not OID.fullmatch(oid) for oid in changed.values()):
            raise NoAnswer("files")
        self.git("read-tree", self.root.get(base) or base)
        modes = {}
        for line in self.git("ls-files", "-s", "-z").decode("utf-8", "surrogateescape").split("\0"):
            if line:
                meta, path = line.split("\t", 1)
                if path in changed:
                    modes[path] = meta.split()[0]
        lines = [f"0 {ZERO}\t{path}\0" for path in gone - set(changed)]
        lines += [f"{modes.get(path, '100644')} {oid}\t{path}\0" for path, oid in changed.items()]
        # (the list gives no mode: a script that can be run, 22 Dec .github/read_tree.sh, is looked up in its folder)
        new = [path for path in changed if not path.startswith(LEAN)]
        for again in (False, True):
            self.git("update-index", "-z", "--index-info", data="".join(lines).encode("utf-8", "surrogateescape"))
            if self.git("write-tree", "--missing-ok").decode().strip() == self.root[head]:
                return changed
            if again or not new:
                raise NoAnswer("folders")
            lines = [f"{self.mode(head, path)} {changed[path]}\t{path}\0" for path in new]

    def map_paths(self, main, head):
        """Verified per-parent path union for a blocker, relative to this main's base.

        An endpoint comparison alone can hide a change restored by a later
        commit/merge. Rebuild missing history trees before using the same log
        rule as pinned/stale map rechecks; missing history is never absence.
        """
        def comparison(start, end):
            said = self.compare(start, end)
            if said["base_commit"]["sha"] != start or len(said["files"]) >= FILES:
                raise NoAnswer("comparison incomplete")
            self.git("--shallow-file", "", "rev-list", "--count", start, end)
            bases = self.git("--shallow-file", "", "merge-base", "--all", start, end).decode().split()
            if len(bases) != 1 or bases[0] != said["merge_base_commit"]["sha"]:
                raise NoAnswer("merge base unverified")
            data = self.git("cat-file", "commit", end)
            if oid_of("commit", data) != end:
                raise NoAnswer("head id")
            self.root[end] = data[5:45].decode()
            return bases[0], said["files"]

        base, files = comparison(main, head)
        if base == main:
            # As in pinned rechecks: the head may include a newer unknown main.
            raise NoAnswer("head on last known main")
        self.folders(base, head, files)
        rows = self.git("rev-list", "--reverse", "--topo-order", "--parents", f"{base}..{head}").decode().splitlines()
        checked = set()
        for row in rows:
            for commit in row.split():
                if commit in checked:
                    continue
                if time.monotonic() >= self.api.end:
                    raise NoAnswer("history tree time cap")
                try:
                    self.git("ls-tree", "-r", "-d", commit)
                except BAD:
                    ancestor, changed = comparison(base, commit)
                    self.folders(ancestor, commit, changed)
                checked.add(commit)
        paths = self.git("log", "-m", "--no-renames", "--name-only", "--format=", "-z", f"{base}..{head}").decode().split("\0")
        paths = sorted({p for p in paths if p})
        if any("\n" in p or "\t" in p for p in paths):
            raise NoAnswer("map path")
        return base, paths

    def mode(self, head, path):
        """A file's mode, from its folder's own list and those above it, each asked for once."""
        at, parts = self.root[head], path.split("/")
        for part in parts:
            if at not in self.lists:
                if len(self.lists) >= 12:
                    raise NoAnswer("modes")
                self.lists[at] = {row["path"]: row for row in self.api.get(f"git/trees/{at}")["tree"]}
            row = self.lists[at].get(part) or {}
            at = row.get("sha")
        if row.get("type") != "blob" or not re.fullmatch("100644|100755|120000", row["mode"]):
            raise NoAnswer("modes")
        return row["mode"]

    def rows(self, base, head, said, most):
        """Every commit of a comparison, from its first page <said> on."""
        commits, size = list(said["commits"]), len(said["commits"])
        if size and size < said["total_commits"]:
            pages = -(-said["total_commits"] // size)
            if pages > max(most, most * 100 // size):
                raise NoAnswer("too far")
            for more in self.api.each(lambda n: self.api.get(f"compare/{base}...{head}?per_page=100&page={n}"), range(2, pages + 1)):
                commits += more["commits"] if more else []
        if len(commits) != said["total_commits"]:
            raise NoAnswer("commits")
        return commits

    def to(self, base, head):
        """main's tip, its folders made from those of base, an older main. A list of files that is full is taken in shorter
        steps along main's own line. No commit of main's is kept: one read here says what its folder is."""
        def step(aim):
            said = self.api.get(f"compare/{base}...{aim}?per_page=100")
            if said["status"] != "ahead" or said["merge_base_commit"]["sha"] != base:
                raise NoAnswer("not ahead")
            return said

        said = step(head)
        rows = {row["sha"]: row for row in self.rows(base, head, said, PAGES)}
        line, at = [], head
        while at != base:
            if at not in rows or not rows[at]["parents"]:
                raise NoAnswer("history")
            line.append(at)
            at = rows[at]["parents"][0]["sha"]
        line.reverse()
        size = len(line)
        for _ in range(STEPS):
            aim, files = line[min(size, len(line)) - 1], said["files"]
            if len(files) < FILES:
                row = rows[aim]
                self.root[aim] = commit_bytes(aim, row["commit"], row["parents"])[5:45].decode()
                self.folders(base, aim, files)
                if aim == head:
                    return
                base, line = aim, line[size:]
                size = max(1, min(2 * size, size * (FILES * 4 // 5) // max(1, len(files))))   # (as many commits as should fit)
            elif min(size, len(line)) == 1:
                raise NoAnswer("one commit of too many files")
            else:
                size = min(size, len(line)) // 2
            said = step(line[min(size, len(line)) - 1])
        raise NoAnswer("too far")

    def end(self, main, line=()):
        """main's folders and a head's commits <line> into <git dir>, or nothing."""
        objects = f"{self.stage}/objects"
        own = [d + rest for d in os.listdir(objects) if len(d) == 2 for rest in os.listdir(f"{objects}/{d}")]
        need = [self.root.get(main) or main, *line]
        for at in need:
            if not whole_in(self, at):
                raise NoAnswer("not whole")
        if own:
            # (promised: the files of main that these folders name are on GitHub, as those of this clone's other folders)
            pack = self.git("pack-objects", "-q", "--stdout", data="".join(o + "\n" for o in sorted(own)).encode())
            git(self.directory, "index-pack", "--promisor", "--stdin", data=pack)
        for at in need:
            if not whole(self.directory, at):
                raise NoAnswer("pack")


def whole_in(bring, commit):
    try:
        bring.git("ls-tree", "-r", "-d", commit)
        return True
    except BAD:
        return False


def tip(api, ref):
    said = api.get(f"git/ref/{ref}")
    oid = said["object"]["sha"]
    if said["ref"] != f"refs/{ref}" or said["object"]["type"] != "commit" or not OID.fullmatch(oid):
        raise NoAnswer("ref")
    return oid


def new_main(api, bring, haves):
    """main's tip, its folders made, and the main here that Git gave. A tip that is behind that one is a late answer: the one
    here stands."""
    target, start, near = tip(api, "heads/main"), None, None
    for have, *made in haves:
        if not all(OID.fullmatch(oid) for oid in (have, *made)):
            continue
        if made:   # (a main read before over REST, while Git has not brought it: the way from there is shorter)
            if not bring.here(have) and whole(bring.directory, made[0]):
                near = have
                bring.root[have] = bring.git("rev-parse", f"{made[0]}^{{tree}}").decode().strip()
        elif whole(bring.directory, have) and (not start or is_ancestor(bring.directory, start, have)):
            start = have
    if not start:
        raise NoAnswer("no main here")
    if bring.here(target) and is_ancestor(bring.directory, target, start):
        target = start
    if whole_in(bring, target):
        return target, target
    if target not in bring.root:
        bring.to(near or start, target)
    return target, start


def new_head(api, bring, number_, head, main, start):
    if tip(api, f"pull/{number_}/head") != head:
        raise NoAnswer("the head moved")
    said = bring.compare(main, head)
    base, files = said["merge_base_commit"]["sha"], said["files"]
    # (GitHub's merge-base is the one that this clone finds, from the main it has)
    if missing(bring.directory, [base]) or not is_ancestor(bring.directory, base, start):
        raise NoAnswer("a newer main")
    if whole(bring.directory, head):
        return [head]
    line = [row["sha"] for row in said["commits_all"]]
    if len(line) > COMMITS:
        raise NoAnswer("too many commits")
    if len(files) >= FILES:
        files, page = [], 0
        while page < 30:
            page += 1
            more = api_list(api, f"pulls/{number_}/files?per_page=100&page={page}")
            files += more
            if len(more) < 100:
                break
    for commit in line:
        first = bring.parent(commit)
        if len(line) == 1 and first == base:
            bring.folders(base, commit, files)
        elif not whole_in(bring, commit):
            step = bring.compare(first, commit)
            if step["merge_base_commit"]["sha"] != first or len(step["files"]) >= FILES:
                raise NoAnswer("a commit's files")
            bring.folders(first, commit, step["files"])
    texts = {row["sha"]: added(row) for row in files if row["status"] != "removed"}
    ask = {row["sha"]: (row["sha"], head, row["filename"]) for row in files if row["status"] != "removed"}
    absent = missing(bring.stage, sorted(ask), bring.env)
    if None in read_blobs(api, bring.stage, bring.env, [ask[oid] for oid in absent], texts):
        raise NoAnswer("file")
    return line


def api_list(api, path):
    """An answer that is a list, which Api takes for a wrong one."""
    seconds = api.take()
    said = api.ask(f"repos/{api.repository}/{path}", min(20, seconds))
    head, _, body = said.replace(b"\r\n", b"\n").partition(b"\n\n")
    api.heed(head)
    rows = json.loads(body)
    if not isinstance(rows, list):
        raise NoAnswer("files")
    return rows


def read_blobs(api, directory, env, rows, texts=None):
    """Each "<blob> <commit> <path>" into <directory>: from what GitHub's list said, the raw host, or the API."""
    def one(row):
        oid, commit, path = row
        data = (texts or {}).get(oid)
        if data is None:
            data = api.raw(oid, commit, path)
        store(directory, "blob", api.blob(oid) if data is None else data, oid, env)
        return oid
    return api.each(one, rows)


def number_of(text):
    if not text.isdigit():
        raise NoAnswer("pull request")
    return text


def main(args):
    what, directory = args[0], args[1]
    api = Lane(os.environ["REPO"], int(args[-1]))
    lines = [line for line in sys.stdin.read().split("\n") if line]
    try:
        if what == "blobs":
            rows = [line.split("\t") for line in lines]
            if any(len(r) != 3 or not OID.fullmatch(r[0]) or not OID.fullmatch(r[1]) for r in rows):
                raise NoAnswer("rows")
            absent = set(missing(directory, sorted({r[0] for r in rows})))
            rows = list({r[0]: r for r in rows if r[0] in absent}.values())
            if len(rows) > number("OMA_LANE_BLOBS", 500):
                raise NoAnswer(f"{len(rows)} files: too many to read one by one")
            read = read_blobs(api, directory, None, rows)
            print(sum(oid is not None for oid in read))
            return 1 if None in read else 0
        if what == "head":
            print(tip(api, f"pull/{number_of(args[2])}/head"))
            return 0
        with tempfile.TemporaryDirectory(prefix="api-commits.") as stage:
            bring = Bring(api, directory, stage)
            now, start = new_main(api, bring, [line.split() for line in lines])
            top, head, line = bring.root.get(now) or bring.git("rev-parse", f"{now}^{{tree}}").decode().strip(), [], []
            if what == "take":
                if not OID.fullmatch(args[3]):
                    raise NoAnswer("pull request")
                line = new_head(api, bring, number_of(args[2]), args[3], now, start)
                head = [args[3]]
            bring.end(now, line)
        print(now, top, start, *head)
        return 0
    finally:
        print(f"api commits: {what} calls={api.made} raw={number('OMA_LANE_RAW', 60) - api.raw_left}", file=sys.stderr)


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except BAD as error:
        print(f"api commits: not read ({type(error).__name__}: {str(error)[:80]})", file=sys.stderr)
        sys.exit(1)
