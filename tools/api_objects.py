"""Git objects through GitHub's REST API, for the merge step, when GitHub does not answer its Git reads.

Every object is rebuilt here and kept only when its Git id is the id asked for, so an answer that is wrong, cut or in
another shape counts as no answer. Nothing here writes a ref or pushes.

  api_objects.py main <git dir> <its main> <main> <seconds> [<other git dir>...]
      the commit <main>, whole, into <git dir>, which has <its main> whole: rebuilt from the newest main already on this
      runner (the other git dirs) and the files changed since. The caller adds it to the shallow file and names it.
  api_objects.py heads <git dir> <bare dir> <seconds> [<directory of answers to keep>] < "<head>\t<path>\t<a git dir with the checked file, or ->"
      each head's commit and its file. Prints "<head>\t<path>\t<blob>" for each one that is whole; a head that is not
      printed was not read. A head's trees are not read: its own list of proofs/ alone is 81,525 names and 21 MB through REST
      (22 Dec), which cuts a list at 100,000, and the main it was made from left this runner long ago. So the head's tree
      id does not prove which blob is the file's: two answers of GitHub's have to name the same one, the commit's list of
      changed files and the path looked up at that commit. The blob goes to <git dir>, as part of the main about to be made; the
      commit to <bare dir>, since a commit without its trees would be taken there for a head that was read.

GitHub is asked through the shell's own gh, as tools/verify_writer_head.py api_refs does: eight calls at a time, at most
OMA_API_OBJECT_CALLS (160) a run, none after <seconds>, and none once GitHub says, in an answer or in a refusal, that
fewer than OMA_API_OBJECT_FLOOR (2000) calls are left in the hour. A time to wait (Retry-After, or X-RateLimit-Reset
with no call left) holds every call until then, an hour at most; it goes to the file OMA_API_OBJECT_WAIT, for the next
leaders. OMA_API_OBJECT_QUERY=1: main's files are first asked in GraphQL queries. The number of calls made goes to
stderr.
"""
import base64
import concurrent.futures
import datetime
import hashlib
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse

OID = re.compile(r"[0-9a-f]{40}")
ZERO = "0" * 40
PAUSE = (0.5, 1.5) if "OMA_THIN_PAUSE" not in os.environ else (0, 0.1)   # (tests)
FILES = 300   # a comparison or a commit lists no more files than this


class NoAnswer(Exception):
    """GitHub did not give the object: nothing is built from it."""


BAD = (NoAnswer, KeyError, IndexError, TypeError, ValueError, AttributeError, OSError, subprocess.SubprocessError)


def number(name, default):
    value = os.environ.get(name, "")
    return int(value) if re.fullmatch(r"[0-9]{1,6}", value) else default


def oid_of(kind, data):
    return hashlib.sha1(b"%s %d\0" % (kind.encode(), len(data)) + data).hexdigest()


def git(directory, *args, data=None, env=None):
    return subprocess.run(["git", "--git-dir", directory, *args], input=data, capture_output=True, check=True, timeout=60,
                          env={**os.environ, "GIT_NO_LAZY_FETCH": "1", "LC_ALL": "C", **(env or {})}).stdout


def ask_gh(path, seconds):
    return subprocess.run(["bash", "-c", 'gh api -i --hostname github.com "$1"', "_", path], capture_output=True,
                          check=True, timeout=seconds).stdout


def query_gh(body, seconds):
    return subprocess.run(["bash", "-c", "gh api graphql --hostname github.com --input -"], input=body.encode(),
                          capture_output=True, check=True, timeout=seconds).stdout


class Api:
    def __init__(self, repository, seconds, ask=ask_gh, query=query_gh):
        if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
            raise NoAnswer("repository")
        self.repository, self.ask, self.query, self.end = repository, ask, query, time.monotonic() + seconds
        self.left, self.floor, self.made = number("OMA_API_OBJECT_CALLS", 160), number("OMA_API_OBJECT_FLOOR", 2000), 0
        self.lock, self.hold, self.note = threading.Lock(), 0, os.environ.get("OMA_API_OBJECT_WAIT", "")
        try:
            with open(self.note, encoding="ascii") as text:
                self.hold = min(int(text.read(20)), int(time.time()) + 3600)
        except (OSError, ValueError):
            pass

    def take(self):
        """One call: the seconds it may last. When GitHub said to wait, it waits first, or gives up at once."""
        while (wait := self.hold - time.time()) > 0:
            if wait > self.end - time.monotonic() - 1:
                raise NoAnswer("GitHub said to wait")
            time.sleep(wait)
        seconds = self.end - time.monotonic()
        with self.lock:
            if self.left <= 0 or seconds < 1:
                raise NoAnswer("no call left")
            self.left -= 1
            self.made += 1
        return seconds

    def heed(self, head):
        """The limits that an answer's headers give, a refusal's as well."""
        remaining = re.search(rb"(?im)^x-ratelimit-remaining: *([0-9]+)$", head)
        wait = re.search(rb"(?im)^retry-after: *([0-9]{1,6})$", head)
        reset = re.search(rb"(?im)^x-ratelimit-reset: *([0-9]{10})$", head)
        now, until = int(time.time()), 0
        if wait and int(wait[1]):
            until = now + int(wait[1]) + 1
        if remaining and int(remaining[1]) == 0 and reset:
            until = max(until, int(reset[1]) + 1)
        until = min(until, now + 3600)
        with self.lock:
            if remaining and int(remaining[1]) < self.floor:
                self.left = 0
            if until > self.hold:
                self.hold = until
                if self.note:
                    try:
                        with open(f"{self.note}.{os.getpid()}", "w", encoding="ascii") as text:
                            text.write(str(until))
                        os.replace(text.name, self.note)
                        with open(os.path.join(os.path.dirname(self.note), "merger_out.txt"), "a", encoding="ascii") as log:
                            log.write(f"{time.strftime('%H:%M:%S', time.gmtime())} rest objects: GitHub says to wait {until - now} s\n")
                    except OSError:
                        pass

    def once(self, path):
        seconds = self.take()
        try:
            said = self.ask(f"repos/{self.repository}/{path}", min(20, seconds))
        except subprocess.CalledProcessError as error:
            self.heed((error.stdout or b"").replace(b"\r\n", b"\n").partition(b"\n\n")[0])
            raise
        head, blank, body = said.replace(b"\r\n", b"\n").partition(b"\n\n")
        if not blank:
            raise ValueError("no headers")
        self.heed(head)
        answer = json.loads(body)
        if not isinstance(answer, dict):
            raise ValueError("not an object")
        return answer

    def get(self, path):
        # A refusal comes back at once, and REST gives some too (22 Dec 18:17Z, contents: the words of Git's refusals):
        # this object alone is asked again, up to four times, after short uneven pauses.
        for again in range(1, 6):
            try:
                return self.once(path)
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                if again == 5 or re.match(rb"HTTP/[0-9.]+ (404|409|410|422)\b", getattr(error, "stdout", None) or b""):
                    raise NoAnswer(path.split("?")[0]) from error
            time.sleep(min(again * random.uniform(*PAUSE), max(0, self.end - time.monotonic())))

    def blob(self, oid):
        said = self.get(f"git/blobs/{oid}")
        if said["encoding"] != "base64":
            raise NoAnswer("blob")
        data = base64.b64decode(said["content"])
        if oid_of("blob", data) != oid:
            raise NoAnswer("blob")
        return data

    def texts(self, oids):
        """The blobs that one GraphQL query gives whole, by id, instead of a call for each. The rest are asked
        through REST."""
        seconds = self.take()
        owner, name = self.repository.split("/")
        fields = " ".join(f'b{i}:object(oid:"{oid}"){{... on Blob{{isTruncated text}}}}' for i, oid in enumerate(oids))
        query = f'query{{repository(owner:"{owner}",name:"{name}"){{{fields}}}}}'
        try:
            said = json.loads(self.query(json.dumps({"query": query}), min(15, seconds)))["data"]["repository"]
        except BAD:
            return {}
        texts = [((said.get(f"b{i}") or {}).get("text") or "").encode() for i in range(len(oids))]
        return {oid: text for oid, text in zip(oids, texts) if oid_of("blob", text) == oid}

    def each(self, work, items):
        def one(item):
            try:
                return work(item)
            except BAD:
                return None
        with concurrent.futures.ThreadPoolExecutor(8) as pool:
            return list(pool.map(one, items))


def stamps(date):
    """Git's "<seconds> <zone>" for a date of the API, which drops the zone: every zone, the likeliest first."""
    seconds = int(datetime.datetime.fromisoformat(date.replace("Z", "+00:00")).timestamp())
    return [f"{seconds} {'-' if m < 0 else '+'}{abs(m) // 60:02d}{abs(m) % 60:02d}"
            for m in sorted(range(-12 * 60, 14 * 60 + 1, 15), key=abs)]


def commit_bytes(oid, commit, parents):
    """The commit <oid> as Git stores it, from the API's description. NoAnswer unless its id is <oid>."""
    said = commit.get("verification") or {}
    if said.get("payload") and said.get("signature"):
        head, _, body = said["payload"].partition("\n\n")
        lines = said["signature"].rstrip("\n").replace("\n", "\n ")
        for end in ("", "\n ", "\n \n "):
            data = f"{head}\ngpgsig {lines}{end}\n\n{body}".encode()
            if oid_of("commit", data) == oid:
                return data
        raise NoAnswer("signed commit")
    author, committer = commit["author"], commit["committer"]
    first = f"tree {commit['tree']['sha']}\n" + "".join(f"parent {p['sha']}\n" for p in parents)
    ours, theirs = stamps(author["date"]), stamps(committer["date"])
    pairs = list(zip(ours, theirs)) + [(a, c) for a in ours for c in theirs]
    for end in ("\n", ""):
        for a, c in pairs:
            data = (f"{first}author {author['name']} <{author['email']}> {a}\n"
                    f"committer {committer['name']} <{committer['email']}> {c}\n\n{commit['message']}{end}").encode()
            if oid_of("commit", data) == oid:
                return data
    raise NoAnswer("commit")


def added(row):
    """An added file's bytes from the patch in a comparison or a commit, or None: most of main's new files need no call."""
    lines = (row.get("patch") or "").split("\n")
    if row.get("status") != "added" or not re.match(r"@@ -0,0 \+1(,[0-9]+)? @@", lines[0]):
        return None
    last = "" if lines[-1].startswith("\\") else "\n"
    text = "\n".join(line[1:] for line in lines[1:] if line.startswith("+")) + last
    data = text.encode()
    return data if oid_of("blob", data) == row["sha"] else None


def store(directory, kind, data, oid, env=None):
    if oid_of(kind, data) != oid or \
            git(directory, "hash-object", "-t", kind, "-w", "--stdin", data=data, env=env).decode().strip() != oid:
        raise NoAnswer("object id")


def missing(directory, oids, env=None):
    said = git(directory, "cat-file", "--batch-check=%(objectname)", data="".join(o + "\n" for o in oids).encode(), env=env)
    return [line.split()[0].decode() for line in said.splitlines() if line.endswith(b" missing")]


def mains(directories):
    """The mains on this runner, the newest first."""
    found = {}
    for directory in directories:
        try:
            for line in git(directory, "for-each-ref", "--format=%(committerdate:unix) %(objectname)", "refs/oma/main",
                            "refs/oma/recent-main/", "refs/remotes/origin/main", "refs/heads/main").decode().splitlines():
                date, oid = line.split()
                found[oid] = int(date)
            date, oid = git(directory, "show", "-s", "--format=%ct %H", "HEAD").decode().split()
            found[oid] = int(date)
        except BAD:
            continue
    return sorted(found, key=found.get, reverse=True)


def read_main(api, directory, mine, target, others, stage):
    directories = [directory, *(d for d in others if d != directory)]
    if any(":" in d or "\n" in d or '"' in d for d in directories):
        raise NoAnswer("path")
    git(stage, "init", "-q", "--bare", "--template=")
    env = {"GIT_ALTERNATE_OBJECT_DIRECTORIES": ":".join(f"{d}/objects" for d in directories),
           "GIT_INDEX_FILE": f"{stage}/index"}
    commit = api.get(f"git/commits/{target}")
    data = commit_bytes(target, commit, commit["parents"])
    tree = commit["tree"]["sha"]
    if not data.startswith(f"tree {tree}\n".encode()):
        raise NoAnswer("tree")
    for base in [m for m in mains(directories) if m != target][:3]:   # (<main> itself, not whole here, is no start)
        try:
            said = api.get(f"compare/{base}...{target}?per_page=1")
        except NoAnswer:   # (a main that GitHub does not compare: the next one)
            continue
        if said["status"] == "ahead" and said["merge_base_commit"]["sha"] == base and len(said["files"]) < FILES:
            break
    else:
        raise NoAnswer("no main to start from")
    # The changed files on the older main give the new trees: the root's id says whether they are the right ones.
    changed, gone = {}, set()
    for row in said["files"]:
        if row["status"] == "removed":
            gone.add(row["filename"])
        else:
            changed[row["filename"]] = row["sha"]
            if row["status"] == "renamed":
                gone.add(row["previous_filename"])
    git(stage, "read-tree", base, env=env)
    modes = {}
    for line in git(stage, "ls-files", "-s", "-z", env=env).decode("utf-8", "surrogateescape").split("\0"):
        if line:
            meta, path = line.split("\t", 1)
            if path in changed:
                modes[path] = meta.split()[0]
    lines = [f"0 {ZERO}\t{path}\0" for path in gone - set(changed)]
    lines += [f"{modes.get(path, '100644')} {oid}\t{path}\0" for path, oid in changed.items()]
    git(stage, "update-index", "-z", "--index-info", data="".join(lines).encode("utf-8", "surrogateescape"), env=env)
    if git(stage, "write-tree", "--missing-ok", env=env).decode().strip() != tree:
        raise NoAnswer("tree")
    absent = missing(stage, sorted(set(changed.values())), env)
    # (each goes to <git dir> at once: what was read counts for the next try, here or from another slot)
    here = {row["sha"]: added(row) for row in said["files"]}
    ask = [oid for oid in absent if here[oid] is None]
    if len(ask) > 4 and os.environ.get("OMA_API_OBJECT_QUERY") == "1":
        for some in api.each(api.texts, [ask[i:i + 25] for i in range(0, len(ask), 25)]):
            here.update(some or {})
    if None in api.each(lambda oid: store(directory, "blob", here[oid] or api.blob(oid), oid) or oid, absent):
        raise NoAnswer("blob")
    store(stage, "commit", data, target, env)
    # What the slot's own main lacks, in one pack that git reads whole and names again on its way in.
    delta = git(stage, "diff-tree", "-r", "-t", "--no-renames", "--raw", f"{mine}^{{tree}}", tree, env=env).decode("utf-8", "surrogateescape")
    want = {target, tree}
    for line in delta.splitlines():
        _, mode, _, oid, _ = line.split("\t", 1)[0].split()
        if mode != "160000" and oid != ZERO:
            want.add(oid)
    names = "".join(oid + "\n" for oid in sorted(want)).encode()
    git(directory, "index-pack", "--stdin", data=git(stage, "pack-objects", "-q", "--stdout", data=names, env=env))
    if missing(directory, sorted(want)):
        raise NoAnswer("pack")


def read_head(api, directory, bare, kept, row):
    """The file's blob id, with the blob in <directory> and the commit in <bare>. What GitHub said of a head stays in
    <kept> for the next leader (a push that did not go through); its commit is checked again against its id."""
    head, path, source = row
    note = os.path.join(kept, head) if kept else ""
    try:
        with open(note, encoding="utf-8") as text:
            was = json.load(text)
        data, blob = base64.b64decode(was["commit"]), was["blob"]
        if was["path"] != path or oid_of("commit", data) != head or not OID.fullmatch(blob):
            raise ValueError
    except BAD:
        data, blob = ask_head(api, head, path)
        if note:
            with tempfile.NamedTemporaryFile("w", dir=kept, delete=False, encoding="utf-8") as text:
                json.dump({"path": path, "blob": blob, "commit": base64.b64encode(data).decode()}, text)
            os.replace(text.name, note)
    if missing(directory, [blob]):
        content = None
        if source != "-" and not missing(source, [blob]):
            content = git(source, "cat-file", "blob", blob)
        store(directory, "blob", api.blob(blob) if content is None else content, blob)
    store(bare, "commit", data, head)
    return blob


def named(said, path):
    """The blob that a commit's or a comparison's list of changed files gives for <path>, or None."""
    return next((f["sha"] for f in said.get("files") or [] if f["filename"] == path and f["status"] != "removed"), None)


def ask_head(api, head, path):
    said = api.get(f"commits/{head}")
    if said["sha"] != head:
        raise NoAnswer("commit")
    data = commit_bytes(head, said["commit"], said["parents"])
    blob = named(said, path)
    if blob is None:   # not in the head's last commit: in what the whole pull request changes
        blob = named(api.get(f"compare/main...{head}?per_page=1"), path)
    there = api.get(f"contents/{urllib.parse.quote(path)}?ref={head}")
    if there["type"] != "file" or there["path"] != path or there["sha"] != blob or not OID.fullmatch(blob):
        raise NoAnswer("file")
    return data, blob


def main(args):
    what, directory = args[0], args[1]
    api = Api(os.environ["REPO"], 0)
    try:
        if what == "main":
            mine, target, seconds = args[2:5]
            if not OID.fullmatch(mine) or not OID.fullmatch(target):
                raise NoAnswer("ids")
            api.end = time.monotonic() + int(seconds)
            with tempfile.TemporaryDirectory(dir=os.getcwd(), prefix="gm-api.") as stage:
                read_main(api, directory, mine, target, args[5:], stage)
            return 0
        bare, seconds = args[2:4]
        api.end = time.monotonic() + int(seconds)
        rows = [line.split("\t") for line in sys.stdin.read().split("\n") if line]
        if any(len(r) != 3 or not OID.fullmatch(r[0]) for r in rows):
            raise NoAnswer("rows")
        git(bare, "init", "-q", "--bare", "--template=")
        kept = args[4] if len(args) > 4 else ""
        blobs = api.each(lambda row: read_head(api, directory, bare, kept, row), rows)
        for (head, path, _), blob in zip(rows, blobs):
            if blob:
                print(f"{head}\t{path}\t{blob}")
        return 0 if all(blobs) else 1
    finally:
        print(f"api objects: {what} calls={api.made}", file=sys.stderr)


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except BAD as error:
        print(f"api objects: not read ({type(error).__name__}: {str(error)[:80]})", file=sys.stderr)
        sys.exit(1)
