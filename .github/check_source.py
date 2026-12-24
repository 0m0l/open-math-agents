#!/usr/bin/env python3
"""What one check-proof run reads of this repository, read through GitHub's REST API instead of Git.

GitHub recommends at most 15 Git read operations a second per repository, whoever makes them, and answers 429 above
its limit (docs.github.com, "Repository limits"). A sparse, blobless checkout is several such reads, and one refused
read ended the check with no verdict. The REST API has its own budget (for a repository's Actions token 15,000 calls an
hour on Enterprise Cloud, else 1,000: read from each answer, never assumed), which every workflow of the repository
shares. An ordinary check makes 8 calls, three of them for Lean (tests/test_check_source.py counts them).

  change              the pull request's change, as `git diff --name-status` prints it (GitHub's merge commit against
                      its first parent, from the commit saved in <state>/commit.json)
  submission FILE     the submitted file, by the blob id of that merge commit
  main                pins main: its commit and the ids of its trees (also to GITHUB_OUTPUT), and lists its files: the
                      list in the artifact check-source of a run on main, with what changed since
  trusted             makes ./tools and ./data equal to main's trees: from that artifact, and from main for what differs
  index FILE          writes the list of main's files, for the next artifact (check-source.yml)
  lean COMMIT         Lean as warm-lean-cache.yml saved it on main for this pin, in ELAN_HOME and OMA_FC/.lake
                      (GITHUB_OUTPUT saved=1); saved=0: neither is there, it is to be installed
  get PATH DEST       a file of the pinned main; exit 3 when main does not have it
  inputs FILE         the merged files the linter reads for FILE, and which already-proved paths main has (base.txt)
  absent FILE         before a rejection by the linter: the merged files it missed are not on main (else a fault)
  closure FILE        every merged module FILE needs, directly or not, is here (else a fault, never a rejection)

Every object is checked against its Git id, and so is every list of files: a list that gives its tree's id is complete,
so a name that is not in it is not on main. That alone counts as absent, never a 404: a list that cannot be had is a fault.
Files are asked of GitHub's raw host first, which is not counted in the hour, and of the API when it does not give the
right bytes. A refused read is asked again (Retry-After, the limit's reset, else a growing pause, with jitter) until
this run has waited PATIENCE seconds in all. Then the verdict is a fault that says so: a fault is checked again and is
never held against the author.
"""
import concurrent.futures
import contextlib
import hashlib
import http.client
import io
import json
import os
from pathlib import Path
import random
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

PATIENCE = 900
LATE = (5, 15, 30, 60)  # pauses before a merge commit's list of files, empty so far, is asked again
LISTED = {}  # tree id: {path: (mode, id)}
FLAT = ("proofs", "statements", "reductions")  # folders without folders in them, too large for GitHub's recursive list
MOST_FILES = 300  # GitHub gives no more in one comparison
NOT_WHOLE = (KeyError, ValueError, RuntimeError, OSError, EOFError, zipfile.BadZipFile, tarfile.TarError, zlib.error)
SHORT = 60  # for what a check can do without
LEAN_SECONDS = 240  # for the saved copy of Lean, 3.3 GB: both tries
PARTS, PART_BYTES = 8, 67108864  # downloaded at a time, and the size of one
LEAN_FOLDERS = ("elan", "fc/.lake")  # what it holds
JSON, RAW = "application/vnd.github+json", "application/vnd.github.raw+json"
STATE = Path(os.environ.get("RUNNER_TEMP") or "/tmp") / "check-source"
LIBRARIES = (("statements", "OMAStatements.S_"), ("reductions", "OMAReductions.R_"))
remaining = limit = None  # calls left in the token's hour, and its limit, from the last answer
calls = 0
raw_misses = 0


class Unreadable(Exception):
    pass


def log(text):
    print(f"check-source: {text}", file=sys.stderr, flush=True)


def waited(more=0):
    """Seconds this run has spent waiting, over all its steps."""
    path = STATE / "waited"
    total = (float(path.read_text()) if path.is_file() else 0.0) + more
    if more:
        path.write_text(str(total))
    return total


def pause(headers, body, code, tries):
    """How long GitHub asks us to wait; None when this answer will not change."""
    after, reset = headers.get("Retry-After") or "", headers.get("X-RateLimit-Reset") or ""
    spent = headers.get("X-RateLimit-Remaining") == "0"
    if after.isdigit():
        wait = int(after)
    elif spent and reset.isdigit():
        wait = max(1, int(reset) - time.time())
    elif code in (403, 429) and b"rate limit" in body.lower():
        wait = min(240, 60 * 2 ** (tries - 1))  # GitHub's advice for its secondary limits: a minute, then longer
    elif code == 429:
        # "gitmon refuses to schedule us": the servers that hold the repository are busy, for seconds
        wait = min(240, 15 * 2 ** (tries - 1))
    elif code >= 500 or code == 0:
        wait = min(60, 5 * 2 ** (tries - 1))
    else:
        return 5 * tries if code in (403, 404) and tries < 4 else None
    return wait + random.uniform(1, max(5, wait / 4))


def api(path, accept=JSON, absent=False, patience=PATIENCE):
    """GET repos/<repository>/<path>: its body, or None for a 404 where `absent` makes that an answer."""
    global remaining, limit, calls
    before = waited()
    url = f"{os.environ.get('GITHUB_API_URL', 'https://api.github.com')}/repos/{os.environ['GITHUB_REPOSITORY']}/{path}"
    tries = 0
    while True:
        tries += 1
        calls += 1
        request = urllib.request.Request(url, headers={"Accept": accept, "User-Agent": "check-proof",
                                                       "X-GitHub-Api-Version": "2022-11-28"})
        # Not sent on to another host if GitHub redirects.
        request.add_unredirected_header("Authorization", f"Bearer {os.environ['GH_TOKEN']}")
        headers, body = {}, b""
        try:
            with urllib.request.urlopen(request, timeout=60) as answer:
                body = answer.read()
                left, most = (answer.headers.get(f"X-RateLimit-{name}") or "" for name in ("Remaining", "Limit"))
                if left.isdigit() and most.isdigit():
                    remaining, limit = int(left), int(most)
                return body
        except urllib.error.HTTPError as error:
            code, headers = error.code, error.headers
            try:
                body = error.read(4096)
            except (OSError, http.client.HTTPException):
                pass
            what = f"HTTP {code}"
        except (OSError, http.client.HTTPException) as error:
            code, what = 0, type(error).__name__
        if code == 404 and absent:
            return None
        wait = pause(headers, body, code, tries)
        if wait is None:
            raise Unreadable(f"GitHub answered {what} for {path.split('?')[0]}")
        if waited() + wait > min(PATIENCE, before + patience):
            raise Unreadable(f"GitHub refused this check's reads ({what}) for {waited() / 60:.0f} min, and asks for "
                             f"{wait / 60:.0f} more")
        log(f"{what} for {path.split('?')[0]}: asked again in {wait:.0f} s")
        time.sleep(wait)
        waited(wait)


def api_json(path, **options):
    try:
        return json.loads(api(path, **options))
    except ValueError:
        raise Unreadable(f"GitHub's answer for {path.split('?')[0]} is not JSON") from None


def object_id(kind, data):
    return hashlib.sha1(b"%s %d\0" % (kind.encode(), len(data)) + data).hexdigest()


def blob(sha):
    if not re.fullmatch(r"[0-9a-f]{40}", sha or ""):
        raise Unreadable(f"no blob id: {sha!r}")
    for _ in range(3):
        data = api(f"git/blobs/{sha}", RAW)
        if object_id("blob", data) == sha:
            return data
    raise Unreadable(f"blob {sha} came back with other bytes")


def raw(commit, path, sha):
    """The blob `sha`, which `commit` has at `path`, from GitHub's raw host; None when it does not give these bytes."""
    global raw_misses
    if raw_misses >= 3:
        return None
    url = "/".join((os.environ.get("OMA_RAW_URL") or "https://raw.githubusercontent.com", os.environ["GITHUB_REPOSITORY"],
                    commit, urllib.parse.quote(os.fsencode(path))))
    try:
        request = urllib.request.Request(url, headers={"User-Agent": "check-proof"})  # (and no token)
        with urllib.request.urlopen(request, timeout=20) as answer:
            data = answer.read()
        if object_id("blob", data) == sha:
            return data
    except (OSError, http.client.HTTPException):
        pass
    raw_misses += 1
    return None


def fetch(commit, path, sha):
    data = raw(commit, path, sha)
    return blob(sha) if data is None else data


# ---- the pull request -------------------------------------------------------------------------
STATUS = {"added": "A", "modified": "M", "removed": "D", "renamed": "R100", "copied": "A", "changed": "T"}


def merge_commit():
    commit = json.loads((STATE / "commit.json").read_text(encoding="utf-8"))
    parents = [p["sha"] for p in commit["parents"]]
    if commit["sha"] != os.environ["GITHUB_SHA"] or len(parents) != 2 or parents[1] != os.environ["HEAD_SHA"]:
        raise Unreadable("GitHub's merge commit is not the one of this pull request's head")
    return commit, parents[0]


def quoted(name):
    """One name on one line: anything unusual is quoted, so the caller's pattern refuses it. A space is unusual: the
    caller's `read` drops those at the ends."""
    return name if re.fullmatch(r"[!#-\[\]-~]+", name) else json.dumps(name)


def late_list(commit, base):
    """The files of a merge commit whose list came back empty although its tree is not its first parent's: in the first
    minutes of a commit GitHub can answer before it has the list. Asked again after growing pauses, then of GitHub's
    comparison of the two commits. An empty list is never taken for an answer; the one found is saved for `submission`."""
    sha, files = commit["sha"], []
    for wait in LATE:
        wait += random.uniform(0, wait / 2)
        if waited() + wait > PATIENCE:
            break
        log(f"GitHub lists no file for a merge commit that changes some: asked again in {wait:.0f} s")
        time.sleep(wait)
        waited(wait)
        again = api_json(f"commits/{sha}")
        if again["sha"] != sha or [p["sha"] for p in again["parents"]] != [p["sha"] for p in commit["parents"]]:
            raise Unreadable("GitHub's answer is about another commit")
        files = again.get("files") or []
        if files:
            break
    else:
        log("still no file: asked of GitHub's comparison with the first parent")
    if not files:
        # (`base` is an ancestor of the merge commit, so this is the same diff)
        answer = api_json(f"compare/{base}...{sha}")
        if [answer["status"], answer["base_commit"]["sha"], answer["merge_base_commit"]["sha"]] != ["ahead", base, base]:
            raise Unreadable("GitHub's comparison is not the one of this merge commit")
        files = answer.get("files") or []
    if not files:
        raise Unreadable("GitHub lists no file for a merge commit that changes some")
    (STATE / "commit.json").write_text(json.dumps({**commit, "files": files}), encoding="utf-8")
    return files


def change():
    commit, base = merge_commit()
    files = commit.get("files") or []
    if not files and api_json(f"git/commits/{base}")["tree"]["sha"] != commit["commit"]["tree"]["sha"]:
        files = late_list(commit, base)
    for file in files:
        names = [file["previous_filename"]] if file["status"] == "renamed" else []
        print("\t".join([STATUS.get(file["status"], "X"), *map(quoted, [*names, file["filename"]])]))


def submission(path):
    commit, _ = merge_commit()
    file, = commit["files"]
    if file["filename"] != path:
        raise Unreadable("the submitted file changed")
    # The blob's bytes: a symlink stays the text of its target.
    write(path, fetch(os.environ["GITHUB_SHA"], path, file["sha"]))


def write(path, data, mode=0o644):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.is_symlink() or path.exists():
        path.unlink()
    path.write_bytes(data)
    path.chmod(mode)


# ---- main -------------------------------------------------------------------------------------
def main_state():
    return json.loads((STATE / "main.json").read_text())


def changes(base, head, budget):
    """(the files that differ from `base` to `head`, a later commit of main, as GitHub's comparisons list them; the last
    commit). One comparison gives 300 files at most: a longer one is asked in two halves of main's own line of commits."""
    if not budget:
        raise Unreadable("main has changed too much since the saved list")
    budget.pop()
    answer = api_json(f"compare/{base}...{head}", patience=SHORT)
    if answer["status"] not in ("ahead", "identical"):
        raise Unreadable(f"main is {answer['status']}")
    commits = answer["commits"]
    last = commits[-1] if commits else answer["base_commit"]
    if len(answer["files"]) < MOST_FILES:
        return answer["files"], last
    known, line, at = {commit["sha"]: commit for commit in commits}, [], last["sha"]
    while at in known:
        line.append(at)
        at = known[at]["parents"][0]["sha"]
    if len(line) < 2:
        raise Unreadable("one commit of main changes too many files")
    middle = line[len(line) // 2]
    return changes(base, middle, budget)[0] + changes(middle, last["sha"], budget)[0], last


def apply(files, changed):
    for file in changed:
        old = files.pop(file["previous_filename"] if file["status"] == "renamed" else file["filename"], None)
        if file["status"] != "removed":
            files[file["filename"]] = (old or ("100644",))[0], file["sha"]


def pin_main():
    """main's commit, and the ids of its top folders. The saved list with GitHub's comparison applied is main's when it
    gives the id of main's tree; whatever part of it does not is asked of main (listing)."""
    copy, files, folders, tree = saved_copy(), {}, {}, None
    try:
        if copy:
            base, files = read_index(copy)
            changed, last = changes(base, "main", [0] * 12)
            apply(files, changed)
            commit, tree = last["sha"], last["commit"]["tree"]["sha"]
    except (Unreadable, TypeError, AttributeError, *NOT_WHOLE) as error:
        log(f"no saved list of main's files: {type(error).__name__}: {error}")
    for path, value in files.items():
        first, slash, rest = path.partition("/")
        if slash:
            folders.setdefault(first, {})[rest] = value
    top = {path: value for path, value in files.items() if "/" not in path}
    top.update({folder: ("40000", tree_id(rows)) for folder, rows in folders.items()})
    if not files or tree_id(top) != tree:
        # (a comparison does not say which commit is main's last, nor the mode of a new file)
        answer = api_json("branches/main")["commit"]
        commit, tree = answer["sha"], answer["commit"]["tree"]["sha"]
        top = listed(tree)
    state = {"commit": commit, "tree": tree, "tools": top["tools"][1], "data": top["data"][1]}
    if not all(re.fullmatch(r"[0-9a-f]{40}", value) for value in state.values()):
        raise Unreadable("GitHub's answer for main has no ids")
    (STATE / "main.json").write_text(json.dumps({**state, "top": top}))
    shutil.rmtree(STATE / "list", ignore_errors=True)
    (STATE / "list").mkdir()
    for folder, rows in folders.items():
        if tuple(top.get(folder, ())) == ("40000", tree_id(rows)):
            (STATE / "list" / f"{folder}.json").write_text(json.dumps(rows))
    output(**state)


def listed(tree, recursive=False):
    """{path: (mode, id)} of a Git tree, all of it: the list gives the tree's id."""
    if tree not in LISTED:
        rows = {e["path"]: (e["mode"].lstrip("0"), e["sha"]) for e in
                api_json(f"git/trees/{tree}{'?recursive=1' if recursive else ''}")["tree"]
                if not recursive or e["type"] != "tree"}
        if tree_id(rows) != tree:
            raise Unreadable(f"GitHub's list of tree {tree[:10]} is not complete")
        LISTED[tree] = rows
    return LISTED[tree]


def listing(folder):
    """{path in it: (mode, id)} of a top folder of the pinned main, all of it; empty when main has no such folder."""
    memo = STATE / "list" / f"{folder}.json"
    if memo.is_file():
        return json.loads(memo.read_text())
    mode, tree = main_state()["top"].get(folder, ("", ""))
    if mode != "40000":
        return {}
    rows = listed(tree, recursive=folder not in FLAT)
    memo.write_text(json.dumps(rows))
    return rows


def read_index(copy):
    """(commit, {path: (mode, id)}) of the list of main's files in a check-source artifact. Not trusted: pin_main()."""
    with archive(copy) as inner:
        index = json.load(inner.extractfile("index.json"))
    files = {path: (mode, sha) for path, (mode, sha) in index["files"].items()}
    if not all(re.fullmatch(r"[0-7]{6} [0-9a-f]{40}", " ".join(value)) for value in files.values()):
        raise ValueError("not a list of files")
    if not re.fullmatch(r"[0-9a-f]{40}", index["commit"]):
        raise ValueError("no commit")
    return index["commit"], files


def git_list(commit):
    """{path: (mode, id)} of all of main's files, by one Git read (trees only, no file). Never used by a check."""
    url = os.environ.get("OMA_GIT_URL") or f"https://github.com/{os.environ['GITHUB_REPOSITORY']}"
    git = ["git", "-C", str(STATE / "git")]
    shutil.rmtree(STATE / "git", ignore_errors=True)
    subprocess.run(["git", "init", "-q", str(STATE / "git")], check=True, timeout=60)
    subprocess.run([*git, "fetch", "-q", "--depth=1", "--filter=blob:none", "--no-tags", url, commit], check=True,
                   timeout=600)
    rows = subprocess.run([*git, "ls-tree", "-r", "-z", commit], check=True, timeout=60, capture_output=True).stdout
    return {os.fsdecode(name): (mode.decode(), sha.decode()) for row in rows.split(b"\0") if row
            for info, name in [row.split(b"\t", 1)] for mode, _, sha in [info.split()]}


def write_index(path):
    """Of a folder with more than 100,000 entries GitHub's API gives a part only, which listed() refuses. The last list
    with what changed since is enough then; when that chain is broken, this job alone reads the trees with Git."""
    state = main_state()
    files = {name: value for name, value in state["top"].items() if value[0] != "40000"}
    try:
        for folder, (mode, _) in state["top"].items():
            if mode == "40000":
                files.update({f"{folder}/{name}": value for name, value in listing(folder).items()})
    except Unreadable as error:
        log(f"{error}: main's files are listed with Git")
        files = git_list(state["commit"])
    if tree_id(files) != state["tree"]:
        raise Unreadable("the list of main's files is not main's")
    Path(path).write_text(json.dumps({"commit": state["commit"], "files": files}))
    log(f"{len(files)} files of main listed")


def scan(folder):
    """{relative path: (Git mode, blob id)} of a folder on disk, links not followed."""
    found = {}
    for entry in os.scandir(folder):
        if entry.is_dir(follow_symlinks=False):
            found.update({f"{entry.name}/{name}": value for name, value in scan(entry.path).items()})
        elif entry.is_symlink():
            found[entry.name] = "120000", object_id("blob", os.fsencode(os.readlink(entry.path)))
        elif entry.is_file(follow_symlinks=False):
            executable = entry.stat(follow_symlinks=False).st_mode & stat.S_IXUSR
            found[entry.name] = "100755" if executable else "100644", object_id("blob", Path(entry.path).read_bytes())
        else:
            found[entry.name] = "other", ""
    return found


def tree_id(files):
    """The Git id of the tree that holds exactly `files`."""
    entries, folders = {}, {}
    for path, value in files.items():
        first, slash, rest = path.partition("/")
        if slash:
            folders.setdefault(first, {})[rest] = value
        else:
            entries[first] = value
    entries.update({name: ("40000", tree_id(inside)) for name, inside in folders.items()})
    order = sorted(entries, key=lambda name: os.fsencode(name) + (b"/" if entries[name][0] == "40000" else b""))
    return object_id("tree", b"".join(entries[name][0].encode() + b" " + os.fsencode(name) + b"\0" +
                                      bytes.fromhex(entries[name][1]) for name in order))


def output(**values):
    lines = "".join(f"{key}={value}\n" for key, value in values.items())
    print(lines, end="")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
            out.write(lines)


def main_artifact(name, workflow):
    """The newest artifact `name` that a successful run of `workflow` on main uploaded, or None."""
    page = api_json(f"actions/artifacts?name={name}&per_page=100", patience=SHORT)
    rows = [row for row in page["artifacts"] if usable(row, name) and row["workflow_run"]["head_branch"] == "main"
            and row["workflow_run"]["head_repository_id"] == row["workflow_run"]["repository_id"]]
    for row in sorted(rows, key=lambda row: row["created_at"], reverse=True)[:3]:
        if of_main(api_json(f"actions/runs/{int(row['workflow_run']['id'])}", patience=SHORT), workflow):
            return row
    if page["total_count"] <= len(page["artifacts"]):
        return None   # all of that name were seen
    # Not among the last 100 of that name (anyone's pull request can upload some): the workflow's own runs, not each of
    # which uploads one (warm-lean-cache.yml does once a week).
    runs = []
    for event in EVENTS:
        if event == "workflow_dispatch" and runs:
            break
        runs += [run for run in api_json(f"actions/workflows/{workflow}/runs?branch=main&event={event}&status=success"
                                         "&per_page=10", patience=SHORT)["workflow_runs"]
                 if run["event"] == event and of_main(run, workflow)]
    for run in sorted(runs, key=lambda run: run["created_at"], reverse=True)[:10]:
        for row in api_json(f"actions/runs/{int(run['id'])}/artifacts?per_page=100", patience=SHORT)["artifacts"]:
            if usable(row, name):
                return row
    return None


EVENTS = ("push", "schedule", "workflow_dispatch")


def usable(row, name):
    return row["name"] == name and not row["expired"] and re.fullmatch(r"sha256:[0-9a-f]{64}", row.get("digest") or "")


def of_main(run, workflow):
    return (run["event"] in EVENTS and run["head_branch"] == "main" and run["conclusion"] == "success" and
            run["head_repository"]["id"] == run["repository"]["id"] and
            run["path"].partition("@")[0] == f".github/workflows/{workflow}")


@contextlib.contextmanager
def archive(copy):
    """The tar.gz inside a check-source artifact."""
    with zipfile.ZipFile(io.BytesIO(copy)) as outer, \
            tarfile.open(fileobj=io.BytesIO(outer.read("check-source.tar.gz"))) as inner:
        yield inner


def unpack(copy):
    """The files under tools/ and data/ of a check-source artifact."""
    with archive(copy) as inner:
        for member in inner:
            parts = member.name.split("/")
            if member.isreg() and parts[0] in ("tools", "data") and len(parts) > 1 and not {"", ".", ".."} & set(parts):
                write(member.name, inner.extractfile(member).read(), 0o755 if member.mode & stat.S_IXUSR else 0o644)


def saved_copy():
    """The artifact that check-source.yml saved on main, if there is one. It only saves calls: its files and its list are
    compared with main's ids before anything uses them."""
    path = STATE / "copy.zip"
    path.unlink(missing_ok=True)
    try:
        found = main_artifact("check-source", "check-source.yml")
        for _ in range(2 if found else 0):
            data = api(f"actions/artifacts/{int(found['id'])}/zip", patience=SHORT)
            if f"sha256:{hashlib.sha256(data).hexdigest()}" == found["digest"]:
                path.write_bytes(data)
                return data
            log("the saved copy has another digest")
        log("no saved copy from main")
    except (Unreadable, KeyError, TypeError, ValueError, AttributeError) as error:
        log(f"no saved copy: {error}")
    return None


def trusted():
    for folder in ("tools", "data"):
        if os.path.islink(folder) or os.path.isfile(folder):
            os.unlink(folder)
        elif os.path.exists(folder):
            shutil.rmtree(folder)
    try:
        if (STATE / "copy.zip").exists():
            unpack((STATE / "copy.zip").read_bytes())
    except NOT_WHOLE as error:
        log(f"the saved copy of tools/ and data/ is not whole: {error}")
    for folder in ("tools", "data"):
        want = main_state()[folder]
        os.makedirs(folder, exist_ok=True)
        have = scan(folder)
        if all(mode != "other" for mode, _ in have.values()) and tree_id(have) == want:
            log(f"{folder}/ is main's ({len(have)} files)")
            continue
        files = {name: tuple(value) for name, value in listing(folder).items()}
        for name in have:
            if have[name] != files.get(name):
                os.unlink(f"{folder}/{name}")
        # A folder where main has a file: empty by now.
        for parent, _, _ in os.walk(folder, topdown=False):
            if parent != folder and not os.listdir(parent):
                os.rmdir(parent)
        need = [name for name in files if have.get(name) != files[name]]
        log(f"{folder}/: {len(need)} of {len(files)} files read from main")
        commit = main_state()["commit"]
        with concurrent.futures.ThreadPoolExecutor(8) as pool:
            got = dict(zip(need, pool.map(lambda name: raw(commit, f"{folder}/{name}", files[name][1]), need)))
        rest = sum(data is None for data in got.values())
        # The hour's calls are shared by every job of the repository: a whole download may take a fifth of those left.
        if rest > 20 and remaining is None:
            api_json(f"git/trees/{want}")   # (its answer says how many are left)
        if rest > 20 and remaining is not None and 5 * rest > remaining:
            raise Unreadable(f"no saved copy of main's {folder}/, and too few API calls left to read it")
        for name, data in got.items():
            mode, sha = files[name]
            data = blob(sha) if data is None else data
            if mode == "120000":
                os.makedirs(os.path.dirname(f"{folder}/{name}"), exist_ok=True)
                os.symlink(data, os.fsencode(f"{folder}/{name}"))
            else:
                write(f"{folder}/{name}", data, 0o755 if mode == "100755" else 0o644)
        if tree_id(scan(folder)) != want:
            raise Unreadable(f"{folder}/ is not main's after reading it")


class Redirect(urllib.request.HTTPRedirectHandler):
    """Not followed: the answer's Location is read."""
    def redirect_request(self, *_):
        return None


def download(row, dest, end):
    """The artifact of `row` into the file `dest` before `end`; its SHA-256, as its row gives it. In parts, several at a
    time: one stream gave 27 MB/s on a runner."""
    global calls
    url = f"{os.environ.get('GITHUB_API_URL', 'https://api.github.com')}/repos/{os.environ['GITHUB_REPOSITORY']}"
    calls += 1
    try:
        with urllib.request.build_opener(Redirect).open(urllib.request.Request(
                f"{url}/actions/artifacts/{int(row['id'])}/zip", headers={
                    "Accept": JSON, "User-Agent": "check-proof", "Authorization": f"Bearer {os.environ['GH_TOKEN']}"}),
                timeout=30):
            raise OSError("no address for the download")
    except urllib.error.HTTPError as answer:
        if answer.code != 302:
            raise
        storage = answer.headers["Location"]  # it gets no token
    size = int(row["size_in_bytes"])

    def part(start):
        stop = min(start + PART_BYTES, size)
        for last in (False, False, True):
            if time.monotonic() > end:
                raise OSError("too slow")
            try:
                with urllib.request.urlopen(urllib.request.Request(
                        storage, headers={"Range": f"bytes={start}-{stop - 1}"}), timeout=30) as answer:
                    if answer.status != 206:
                        raise OSError(f"HTTP {answer.status} for a part")
                    at = start
                    while data := answer.read1(1 << 20):
                        if time.monotonic() > end:
                            raise OSError("too slow")
                        if at + len(data) > stop:
                            raise OSError("a part is too long")
                        os.pwrite(out.fileno(), data, at)
                        at += len(data)
                    if at != stop:
                        raise OSError("a part was cut")
                    return
            except (OSError, http.client.HTTPException):
                if last:
                    raise

    with open(dest, "wb") as out, concurrent.futures.ThreadPoolExecutor(PARTS) as pool:
        for _ in pool.map(part, range(0, size, PART_BYTES)):  # the first failure cancels the parts not begun
            pass
    with open(dest, "rb") as whole:
        return f"sha256:{hashlib.file_digest(whole, 'sha256').hexdigest()}"


class Checked:
    """A stream for `stays_inside` that hands each block on to `out` only when the next one is asked for: what was in it
    has been checked by then."""
    def __init__(self, stream, out):
        self.stream, self.out, self.held = stream, out, b""

    def read(self, size):
        self.out.write(self.held)
        self.held = self.stream.read(size)
        return self.held


def unpack_lean(archive, home):
    """The saved tree, from the zip `archive` into ELAN_HOME and OMA_FC/.lake: all of it, or an exception."""
    new = Path(tempfile.mkdtemp(prefix="new-", dir=home.parent))
    try:
        with subprocess.Popen(["unzip", "-p", archive, "lean.tar.zst"], stdout=subprocess.PIPE) as unzip, \
                subprocess.Popen(["zstd", "-dc"], stdin=unzip.stdout, stdout=subprocess.PIPE) as zstd, \
                subprocess.Popen(["tar", "-xf", "-", "-C", new, *LEAN_FOLDERS], stdin=subprocess.PIPE) as tar:
            unzip.stdout.close()
            stays_inside(Checked(zstd.stdout, tar.stdin))
        if unzip.returncode or zstd.returncode or tar.returncode:
            raise ValueError("its archive is not whole")
        os.rename(new / "elan", home)
        os.rename(new / "fc/.lake", Path(os.environ["OMA_FC"], ".lake"))
    finally:
        shutil.rmtree(new, ignore_errors=True)


def stays_inside(stream):
    """Reads Lean's archive: ValueError unless every file and link in it stays in elan/ and fc/.lake/."""
    inside = lambda path: path in LEAN_FOLDERS or path.startswith(tuple(f"{folder}/" for folder in LEAN_FOLDERS))
    seen, files, links, folders = set(), set(), set(), set()
    with tarfile.open(fileobj=stream, mode="r|", bufsize=1 << 17) as tar:
        read, last = tar.fileobj.read, [b""]

        def noted(size):
            last[0] = read(size)
            return last[0]
        tar.fileobj.read = noted
        for member in tar:
            tar.members = []  # 170,000 of them
            name, parts, target = member.name, member.name.split("/"), member.linkname.split("/")
            good = inside(name) and not {"", ".", ".."} & set(parts)
            if member.isdir():
                folders.add(name)
            else:
                good = good and name not in seen and name not in LEAN_FOLDERS
                seen.add(name)
                if member.issym():
                    links.add(name)
                    up = next((i for i, part in enumerate(target) if part != ".."), len(target))
                    good = (good and target[0] != "" and ".." not in target[up:] and up < len(parts) and
                            inside("/".join(parts[:len(parts) - 1 - up] + [p for p in target[up:] if p not in ("", ".")])))
                elif member.islnk():
                    good = good and member.linkname in files
                    files.add(name)
                else:
                    good = good and member.isreg()
                    files.add(name)
            if not good:
                raise ValueError(f"{name!r} is not a file, folder or link of its two folders")
            while len(parts) > 1 and "/".join(parts[:-1]) not in folders:
                parts.pop()
                folders.add("/".join(parts))
        # `tar` ends at a block of zeros, but also at a header it can't read: only zeros may stand there and after it.
        while last[0]:
            if last[0].strip(b"\0"):
                raise ValueError("more after its end")
            noted(512)  # looked at before `stream` is asked for more
    if through := links & folders:
        raise ValueError(f"{min(through)!r} is a link and a folder")


def lean(commit):
    """Lean, Mathlib and formal-conjectures' libraries from main's saved copy. No copy is no fault: they are installed."""
    saved, why, dest = 0, "no saved copy of this pin from main", STATE.parent / "lean.zip"
    home = Path(os.environ["ELAN_HOME"])
    try:
        found = main_artifact(f"lean-{commit}", "warm-lean-cache.yml")
        started, tries = time.monotonic(), 0
        end = started + LEAN_SECONDS
        while found and not saved and tries < 2 and time.monotonic() < end:
            tries += 1
            try:
                saved = int(download(found, dest, end) == found["digest"])
                why = f"{dest.stat().st_size / 1e6:.0f} MB" if saved else "the saved copy has another digest"
            except (OSError, http.client.HTTPException) as error:
                why = f"the saved copy could not be read: {error}"
                time.sleep(15 if tries == 1 and time.monotonic() < end else 0)
        if saved:
            saved, loaded = 0, time.monotonic()
            unpack_lean(dest, home)
            saved, why = 1, f"{why} loaded in {loaded - started:.0f} s, unpacked in {time.monotonic() - loaded:.0f} s"
    except (Unreadable, TypeError, AttributeError, *NOT_WHOLE) as error:
        why = f"the saved copy is not used: {error}"
    log(f"Lean {'from the saved copy' if saved else 'installed'} ({why})")
    dest.unlink(missing_ok=True)
    if not saved:
        for folder in (home, Path(os.environ["OMA_FC"], ".lake")):
            shutil.rmtree(folder, ignore_errors=True)
        print(f"::warning::Lean is installed ({why})")
    output(saved=saved)


def on_main(path):
    """(mode, id) of a file of the pinned main, None when it has none there: its folder's whole list says so."""
    folder, _, name = path.partition("/")
    return listing(folder).get(name)


def content(path):
    """The bytes of a file of the pinned main, None when it has none there."""
    found = on_main(path)
    if found is None:
        return None
    mode, sha = found
    if not mode.startswith("100"):
        raise Unreadable(f"{path} is not a plain file on main")
    memo = STATE / "files" / sha
    if not memo.exists():
        memo.parent.mkdir(exist_ok=True)
        memo.write_bytes(fetch(main_state()["commit"], path, sha))
    return memo.read_bytes()


def tool(*args):
    return subprocess.run([sys.executable, "-I", *args], check=True, stdout=subprocess.PIPE,
                          text=True).stdout.split("\n")


def inputs(path):
    for folder, _ in LIBRARIES:  # tools/check.sh prepares a library only where its folder is
        os.makedirs(folder, exist_ok=True)
    for name in filter(None, tool("tools/proof_checkout.py", "--prerequisites", path)):
        data = content(name)
        if data is not None and name != path:
            write(name, data)
    base = [name for name in filter(None, tool("tools/lint.py", "--base-paths", path)) if on_main(name) is not None]
    (STATE / "base.txt").write_text("".join(name + "\n" for name in base))


def absent(path):
    """Before a rejection by the linter: each merged file FILE needs that main does not have is not in the pull request's
    base either (main may have lost it since). Else a fault."""
    base = json.loads((STATE / "commit.json").read_text())["parents"][0]["sha"]
    state = main_state()
    if base == state["commit"]:
        return
    top = listed(api_json(f"git/commits/{base}")["tree"]["sha"])
    for name in filter(None, tool("tools/proof_checkout.py", "--prerequisites", path)):
        folder, _, rest = name.partition("/")
        mode, tree = top.get(folder, ("", ""))
        if on_main(name) is None and mode == "40000" and [mode, tree] != list(state["top"].get(folder, ())) and \
                rest in listed(tree, recursive=folder not in FLAT):
            raise Unreadable(f"{name} is in this pull request's base and no longer on main")


def header_imports(text):
    """The modules a Lean file imports, its header read as Lean does (comments may stand anywhere in it)."""
    found, i, importing = [], 0, False
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                break
        elif text.startswith(("/--", "/-!"), i):  # a doc comment is a token: the header ends before it
            break
        elif text.startswith("/-", i):
            depth, i = 1, i + 3  # as Lean does: the character after "/-" is never the start of "-/" or "/-"
            while i < len(text) and depth:
                step = {"/-": 1, "-/": -1}.get(text[i:i + 2], 0)
                depth, i = depth + step, i + (2 if step else 1)
        else:
            word = re.compile(r"(?:«[^»]*»|[^\s«/-])+").match(text, i)
            if not word:
                break
            i = word.end()
            if importing and word[0] != "all":
                found.append(word[0])
                importing = False
            elif word[0] == "import":
                importing = True
            elif not importing and word[0] not in ("module", "prelude", "public", "private", "meta"):
                break
    return found


def closure(path):
    here = {}
    for folder, prefix in LIBRARIES:
        for file in Path(folder).glob("*.lean"):
            here[prefix + re.sub(r"[^A-Za-z0-9]", "_", file.name[:-5])] = file
    pending, seen = [Path(path)], set()
    while pending:
        for module in header_imports(pending.pop().read_text(encoding="utf-8", errors="replace")):
            if module.startswith(("OMAStatements.", "OMAReductions.")) and module not in seen:
                seen.add(module)
                if module not in here:
                    raise Unreadable(f"merged module {module} is not among the files this check reads")
                pending.append(here[module])
    log(f"{len(seen)} merged modules needed, all here")


def main(args):
    STATE.mkdir(parents=True, exist_ok=True)
    code = run(args)
    if calls:
        log(f"{args[0]}: {calls} API calls; {remaining} of {limit} left this hour")
    return code


def run(args):
    commands = {"change": change, "submission": submission, "main": pin_main, "trusted": trusted, "index": write_index,
                "lean": lean, "inputs": inputs, "absent": absent, "closure": closure}
    try:
        if args[0] == "get":
            data = content(args[1])
            if data is None:
                return 3
            write(args[2], data)
        else:
            commands[args[0]](*args[1:])
    except (Unreadable, KeyError, subprocess.CalledProcessError) as error:
        reason = str(error) if isinstance(error, Unreadable) else f"{type(error).__name__} in {args[0]}"
        log(reason)
        with open("verdict.json", "w", encoding="utf-8") as out:
            json.dump({"verdict": "fault", "reason": f"checker produced no verdict: {reason}. This says nothing about "
                                                     "the submission, which is checked again automatically"}, out)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
