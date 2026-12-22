#!/usr/bin/env python3
"""What one check-proof run reads of this repository, read through GitHub's REST API instead of Git.

GitHub recommends at most 15 Git read operations a second per repository, whoever makes them, and answers 429 above
its limit (docs.github.com, "Repository limits"). A sparse, blobless checkout is several such reads, and one refused
read ended the check with no verdict. The REST API has its own budget (for a repository's Actions token 15,000 calls an
hour on Enterprise Cloud, else 1,000: read from each answer, never assumed) and is refused far less often: here a check
makes about 18 to 24 calls and no Git read.

  change              the pull request's change, as `git diff --name-status` prints it (GitHub's merge commit against
                      its first parent, from the commit saved in <state>/commit.json)
  submission FILE     the submitted file, by the blob id of that merge commit
  main                pins main: its commit and the ids of its tools/ and data/ trees (also to GITHUB_OUTPUT)
  trusted             makes ./tools and ./data equal to main's trees: from the artifact check-source of a run on main,
                      and from main itself for what differs
  lean BASE           whether Lean is restored from main's saved copy (GITHUB_OUTPUT saved=1) or installed (saved=0)
  get PATH DEST       a file of the pinned main; exit 3 when main does not have it
  inputs FILE         the merged files the linter reads for FILE, and which already-proved paths main has (base.txt)
  absent FILE         before a rejection by the linter: the merged files it missed are not on main (else a fault)
  closure FILE        every merged module FILE needs, directly or not, is here (else a fault, never a rejection)

Every object is checked against its Git id. A refused read is asked again (Retry-After, the limit's reset, else a
growing pause, with jitter) until this run has waited PATIENCE seconds in all. Then the verdict is a fault that says
so: a fault is checked again and is never held against the author.
"""
import base64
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
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

PATIENCE = 900
LISTED = {}  # tree id: {name: id}
SHORT = 60  # for what a check can do without
JSON, RAW = "application/vnd.github+json", "application/vnd.github.raw+json"
STATE = Path(os.environ.get("RUNNER_TEMP") or "/tmp") / "check-source"
LIBRARIES = (("statements", "OMAStatements.S_"), ("reductions", "OMAReductions.R_"))
remaining = limit = None  # calls left in the token's hour, and its limit, from the last answer
calls = 0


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


def change():
    commit, base = merge_commit()
    files = commit.get("files") or []
    if not files and api_json(f"git/commits/{base}")["tree"]["sha"] != commit["commit"]["tree"]["sha"]:
        raise Unreadable("GitHub lists no file for a merge commit that changes some")
    for file in files:
        names = [file["previous_filename"]] if file["status"] == "renamed" else []
        print("\t".join([STATUS.get(file["status"], "X"), *map(quoted, [*names, file["filename"]])]))


def submission(path):
    commit, _ = merge_commit()
    file, = commit["files"]
    if file["filename"] != path:
        raise Unreadable("the submitted file changed")
    # The blob's bytes: a symlink stays the text of its target.
    write(path, blob(file["sha"]))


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


def pin_main():
    commit = api_json("branches/main")["commit"]
    trees = {e["path"]: e["sha"] for e in api_json(f"git/trees/{commit['commit']['tree']['sha']}")["tree"]
             if e["type"] == "tree"}
    state = {"commit": commit["sha"], "tree": commit["commit"]["tree"]["sha"], "tools": trees["tools"],
             "data": trees["data"]}
    if not all(re.fullmatch(r"[0-9a-f]{40}", value) for value in state.values()):
        raise Unreadable("GitHub's answer for main has no ids")
    (STATE / "main.json").write_text(json.dumps(state))
    output(**state)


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
    order = sorted(entries, key=lambda name: os.fsencode(name) + (b"/" if name in folders else b""))
    return object_id("tree", b"".join(entries[name][0].encode() + b" " + os.fsencode(name) + b"\0" +
                                      bytes.fromhex(entries[name][1]) for name in order))


def output(**values):
    lines = "".join(f"{key}={value}\n" for key, value in values.items())
    print(lines, end="")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
            out.write(lines)


def main_artifact(name, workflow):
    """The artifact `name` of the last successful run of `workflow` on main, or None."""
    runs = []
    for event in ("push", "schedule", "workflow_dispatch"):
        if event == "workflow_dispatch" and runs:
            break
        listed = api_json(f"actions/workflows/{workflow}/runs?branch=main&event={event}&status=success&per_page=1",
                          patience=SHORT)["workflow_runs"]
        runs += [run for run in listed if run["event"] == event and run["head_branch"] == "main" and
                 run["head_repository"]["id"] == run["repository"]["id"] and
                 run["path"].partition("@")[0] == f".github/workflows/{workflow}"]
    for run in sorted(runs, key=lambda run: run["created_at"], reverse=True):
        for row in api_json(f"actions/runs/{int(run['id'])}/artifacts?per_page=100", patience=SHORT)["artifacts"]:
            digest = row.get("digest") or ""
            if row["name"] == name and not row["expired"] and re.fullmatch(r"sha256:[0-9a-f]{64}", digest):
                return row
    return None


def unpack(data):
    """The files under tools/ and data/ of a check-source artifact."""
    with zipfile.ZipFile(io.BytesIO(data)) as outer, \
            tarfile.open(fileobj=io.BytesIO(outer.read("check-source.tar.gz"))) as inner:
        for member in inner:
            parts = member.name.split("/")
            if member.isreg() and parts[0] in ("tools", "data") and len(parts) > 1 and not {"", ".", ".."} & set(parts):
                write(member.name, inner.extractfile(member).read(), 0o755 if member.mode & stat.S_IXUSR else 0o644)


def saved_copy():
    """tools/ and data/ as check-source.yml saved them on main, if there is a copy. It only saves calls: trusted()
    compares every file with main's ids."""
    try:
        found = main_artifact("check-source", "check-source.yml")
        for _ in range(2 if found else 0):
            data = api(f"actions/artifacts/{int(found['id'])}/zip", patience=SHORT)
            if f"sha256:{hashlib.sha256(data).hexdigest()}" == found["digest"]:
                unpack(data)
                return
            log("the saved copy of tools/ and data/ has another digest")
        log("no saved copy of tools/ and data/ from main")
    except (Unreadable, KeyError, TypeError, ValueError, AttributeError, OSError, EOFError, zipfile.BadZipFile,
            tarfile.TarError, zlib.error) as error:
        log(f"no saved copy of tools/ and data/: {error}")


def trusted():
    for folder in ("tools", "data"):
        if os.path.islink(folder) or os.path.isfile(folder):
            os.unlink(folder)
        elif os.path.exists(folder):
            shutil.rmtree(folder)
    saved_copy()
    for folder in ("tools", "data"):
        want = main_state()[folder]
        os.makedirs(folder, exist_ok=True)
        have = scan(folder)
        if all(mode != "other" for mode, _ in have.values()) and tree_id(have) == want:
            log(f"{folder}/ is main's ({len(have)} files)")
            continue
        listing = api_json(f"git/trees/{want}?recursive=1")
        files = {e["path"]: (e["mode"], e["sha"]) for e in listing["tree"] if e["type"] != "tree"}
        if listing.get("truncated") or tree_id(files) != want:
            raise Unreadable(f"GitHub's list of {folder}/ is not main's")
        for name in have:
            if have[name] != files.get(name):
                os.unlink(f"{folder}/{name}")
        # A folder where main has a file: empty by now.
        for parent, _, _ in os.walk(folder, topdown=False):
            if parent != folder and not os.listdir(parent):
                os.rmdir(parent)
        need = [name for name in files if have.get(name) != files[name]]
        log(f"{folder}/: {len(need)} of {len(files)} files read from main")
        # The hour's calls are shared by every job of the repository: a whole download may take a fifth of those left.
        if len(need) > 20 and remaining is not None and 5 * len(need) > remaining:
            raise Unreadable(f"no saved copy of main's {folder}/, and too few API calls left to read it")
        for name in need:
            mode, sha = files[name]
            if mode == "120000":
                os.makedirs(os.path.dirname(f"{folder}/{name}"), exist_ok=True)
                os.symlink(blob(sha), os.fsencode(f"{folder}/{name}"))
            else:
                write(f"{folder}/{name}", blob(sha), 0o755 if mode == "100755" else 0o644)
        if tree_id(scan(folder)) != want:
            raise Unreadable(f"{folder}/ is not main's after reading it")


def lean(base):
    """Lean is restored from main's saved copy, otherwise installed."""
    saved, why = 0, f"base branch {base}"
    if base == "main":
        try:
            ref = urllib.parse.quote(os.environ["GITHUB_REF"], safe="")
            listed = api_json(f"actions/caches?ref={ref}&per_page=100", patience=SHORT)
            names = [row["key"] for row in listed["actions_caches"]]
            others = sum(name.lower().startswith(("lean-", "check-")) for name in names)
            saved = int(not others and listed["total_count"] == len(names))
            why = f"{listed['total_count']} listed, {others} counted"
        except (Unreadable, KeyError, TypeError, AttributeError) as error:
            why = f"list REFUSED or unreadable: {error}"
    log(f"Lean {'restored from the saved copy' if saved else 'installed'} ({why})")
    if not saved:
        print(f"::warning::Lean is installed ({why})")
    output(saved=saved)


def on_main(path):
    """The bytes of a file of the pinned main, None when it has none there. Each path is asked for once."""
    memo = STATE / "files" / hashlib.sha1(os.fsencode(path)).hexdigest()
    if memo.with_suffix(".absent").exists():
        return None
    if memo.exists():
        return memo.read_bytes()
    memo.parent.mkdir(exist_ok=True)
    where = f"contents/{urllib.parse.quote(path)}?ref={main_state()['commit']}"
    body = api(where, absent=True)
    if body is None:
        memo.with_suffix(".absent").touch()
        return None
    try:
        file = json.loads(body)
        if file["type"] != "file" or file["path"] != path:
            raise ValueError
        # (the API leaves the content out above 1 MB)
        data = base64.b64decode(file["content"]) if file.get("encoding") == "base64" else b""
        if object_id("blob", data) != file["sha"]:
            data = blob(file["sha"])
    except (ValueError, KeyError, TypeError):
        raise Unreadable(f"GitHub's answer for {path} is not a file") from None
    memo.write_bytes(data)
    return data


def tool(*args):
    return subprocess.run([sys.executable, "-I", *args], check=True, stdout=subprocess.PIPE,
                          text=True).stdout.split("\n")


def inputs(path):
    for folder, _ in LIBRARIES:  # tools/check.sh prepares a library only where its folder is
        os.makedirs(folder, exist_ok=True)
    for name in filter(None, tool("tools/proof_checkout.py", "--prerequisites", path)):
        data = on_main(name)
        if data is not None and name != path:
            write(name, data)
    base = [name for name in filter(None, tool("tools/lint.py", "--base-paths", path)) if on_main(name) is not None]
    (STATE / "base.txt").write_text("".join(name + "\n" for name in base))


def listed(tree):
    """{name: id} of a Git tree, all of it: its entries give its id."""
    if tree not in LISTED:
        rows = {e["path"]: (e["mode"].lstrip("0"), e["sha"]) for e in api_json(f"git/trees/{tree}")["tree"]}
        order = sorted(rows, key=lambda name: os.fsencode(name) + (b"/" if rows[name][0] == "40000" else b""))
        if object_id("tree", b"".join(rows[name][0].encode() + b" " + os.fsencode(name) + b"\0" +
                                      bytes.fromhex(rows[name][1]) for name in order)) != tree:
            raise Unreadable(f"GitHub's list of tree {tree[:10]} is not complete")
        LISTED[tree] = {name: sha for name, (_, sha) in rows.items()}
    return LISTED[tree]


def absent(path):
    """Before a rejection: each merged file FILE needs and `inputs` did not find is in neither main's trees nor those of
    the pull request's base. Else a fault: a 404 alone proves nothing."""
    base = json.loads((STATE / "commit.json").read_text())["parents"][0]["sha"]
    roots = main_state()["tree"], api_json(f"git/commits/{base}")["tree"]["sha"]
    for name in filter(None, tool("tools/proof_checkout.py", "--prerequisites", path)):
        if on_main(name) is None:
            for found in roots:
                for part in name.split("/"):
                    found = found and listed(found).get(part)
                if found:
                    raise Unreadable(f"GitHub did not give {name}, which is on main")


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
    commands = {"change": change, "submission": submission, "main": pin_main, "trusted": trusted,
                "lean": lean, "inputs": inputs, "absent": absent, "closure": closure}
    try:
        if args[0] == "get":
            data = on_main(args[1])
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
