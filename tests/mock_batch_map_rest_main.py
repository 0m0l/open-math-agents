#!/usr/bin/env python3
"""File-backed curl replacement. No sockets and no GitHub access."""
import base64
import datetime
import functools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.parse

root = Path(os.environ["REST_FIXTURE"])
args = sys.argv[1:]
assert args[0] == "-q" and "-K" in args and args[args.index("-K") + 1] == "-"
assert not any(a in args for a in ("-L", "--location", "--location-trusted"))
config = sys.stdin.read()
assert "Authorization: Bearer ghs_job_fixture" in config
assert "ghp_personal_fixture" not in config
assert not any("ghs_job_fixture" in a or "ghp_personal_fixture" in a for a in args)
url = urllib.parse.urlsplit(args[-1])
assert url.scheme == "https" and url.netloc == "api.github.com"
path = url.path.removeprefix("/repos/o/r/")
query = urllib.parse.parse_qs(url.query)
with (root / "calls").open("a") as f:
    f.write(path + "?" + url.query + "\n")
settings = json.loads((root / "settings").read_text())
status = settings.get("status", 200)
headers = f"HTTP/2 {status}\r\nX-RateLimit-Remaining: {settings.get('remaining', 4999)}\r\nX-RateLimit-Reset: {int(time.time()) + 3600}\r\n"
if settings.get("headerless"):
    headers = f"HTTP/2 {status}\r\n"
if "retry" in settings:
    headers += f"Retry-After: {settings['retry']}\r\n"
if status == 302:
    headers += "Location: https://redirect.invalid/steal\r\n"
Path(args[args.index("--dump-header") + 1]).write_bytes((headers + "\r\n").encode())


def git(*argv, data=None):
    return subprocess.check_output([os.environ["REST_REAL_GIT"], "-C", str(root / "src"), *argv], input=data)


@functools.lru_cache(maxsize=None)
def rev(name):
    return git("rev-parse", name).decode().strip()


def commit(head, raw=None):
    raw = raw if raw is not None else git("cat-file", "commit", head).decode()
    header, _, message = raw.partition("\n\n")
    rows = header.splitlines()

    def person(kind):
        line = next(row[len(kind) + 1:] for row in rows if row.startswith(kind + " "))
        name, email, seconds, zone = re.fullmatch(r"(.*) <(.*)> ([0-9]+) ([+-][0-9]{4})", line).groups()
        offset = int(zone[1:3]) * 60 + int(zone[3:])
        if zone[0] == "-":
            offset = -offset
        date = datetime.datetime.fromtimestamp(int(seconds), datetime.timezone(datetime.timedelta(minutes=offset))).isoformat()
        return {"name": name, "email": email, "date": date}

    result = {"sha": head, "tree": {"sha": rows[0].removeprefix("tree ")},
            "parents": [{"sha": row[7:]} for row in rows if row.startswith("parent ")],
            "author": person("author"), "committer": person("committer"), "message": message.rstrip("\n")}
    signature = re.search(r"^gpgsig (.*(?:\n .*)*)", header, re.MULTILINE)
    if signature:
        result["verification"] = {"signature": signature[1].replace("\n ", "\n"),
                                  "payload": header[:signature.start()] + "\n" + message}
    return result


def commit_rows(selected):
    raw = git("cat-file", "--batch", data="".join(h + "\n" for h in selected).encode()) if selected else b""
    rows = []
    for h in selected:
        line, _, raw = raw.partition(b"\n")
        n = int(line.split()[2])
        c = commit(h, raw[:n].decode())
        raw = raw[n + 1:]
        rows.append({"sha": h, "parents": c.pop("parents"), "commit": c})
    return rows


def comparison():
    have, head = path.removeprefix("compare/").split("...")
    size, page = int(query["per_page"][0]), int(query.get("page", ["1"])[0])
    heads = git("rev-list", "--reverse", "--topo-order", head, "^" + have).decode().splitlines()
    behind = git("rev-list", have, "^" + head).decode().splitlines()
    status = "diverged" if heads and behind else "ahead" if heads else "behind" if behind else "identical"
    try:
        base = git("merge-base", have, head).decode().strip()
    except subprocess.CalledProcessError:
        base = None
    # GitHub caps Compare commits at 250 TOTAL, regardless of pagination.
    selected = heads[:250][(page - 1) * size:page * size]
    commits = commit_rows(selected)
    if settings.get("bad_head_commit"):
        for row in commits:
            row["commit"]["message"] += "wrong bytes"
    files = []
    if base:
        rows = git("diff", "--name-status", "--no-renames", "-z", base, head).decode().split("\0")[:-1]
        files = [{"filename": name, "status": {"A": "added", "D": "removed", "M": "modified"}[status],
                  "sha": rev(f"{base if status == 'D' else head}:{name}")}
                 for status, name in zip(rows[::2], rows[1::2])]
    if settings.get("omit_file"):
        files = files[1:]
    if settings.get("full_files"):
        files = files * 300
    return {"total_commits": len(heads), "status": status, "base_commit": {"sha": have},
            "merge_base_commit": {"sha": base}, "commits": commits, "files": files}


def history():
    assert query["per_page"] == ["100"]
    head, page = query["sha"][0], int(query["page"][0])
    heads = git("rev-list", "--date-order", head).decode().splitlines()
    if settings.get("missing_list_parent"):
        del heads[1]  # genuine gap even after every available page is consumed
    rows = commit_rows(heads[(page - 1) * 100:page * 100])
    if settings.get("bad_list") and rows:
        rows[0]["commit"]["message"] += "wrong bytes"
    if settings.get("bad_list_parent") and rows:
        rows[0]["parents"] = []
    if settings.get("duplicate_list") and len(rows) > 1:
        rows[1] = rows[0]
    if settings.get("truncated_list") and rows:
        rows.pop()
    if settings.get("changed_list_page") and page > 1:
        rows = commit_rows(heads[:100])
    if settings.get("missing_list_signature"):
        for row in rows:
            row["commit"].pop("verification", None)
    return rows


def answer():
    if status != 200:
        return {"message": "fixture refused"}
    if path == "git/ref/heads/main":
        return {"object": {"type": "commit", "sha": rev("main")}}
    if path.startswith("git/ref/pull/"):
        ref = "refs/" + path.removeprefix("git/ref/")
        return {"ref": ref, "object": {"type": "commit", "sha": rev(ref)}}
    if path.startswith("compare/"):
        return comparison()
    if path == "commits":
        return history()
    if path.startswith("git/commits/"):
        c = commit(path.split("/")[-1])
        if settings.get("bad_commit"):
            c["message"] += "wrong bytes"
        if settings.get("bad_parent"):
            c["parents"] = []
        return c
    if path.startswith("git/trees/"):
        sha = path.split("/")[-1]
        rows = []
        for line in git("ls-tree", "-z", sha).decode().split("\0"):
            if not line:
                continue
            meta, name = line.split("\t")
            mode, kind, blob = meta.split()
            rows.append({"path": name, "mode": mode, "type": kind, "sha": blob})
        if settings.get("bad_tree") and rows:
            rows[0]["sha"] = "0" * 40
        return {"sha": sha, "truncated": settings.get("truncated", False), "tree": rows}
    if path.startswith("git/blobs/"):
        sha = path.split("/")[-1]
        data = git("cat-file", "blob", sha)
        if settings.get("bad_blob"):
            data += b"wrong bytes"
        return {"sha": sha, "encoding": "base64", "content": base64.b64encode(data).decode()}
    raise AssertionError(path)


response = json.dumps(answer())
Path(args[args.index("--output") + 1]).write_text(response)
with (root / "answers").open("a") as f:
    f.write(response + "\n")
sys.exit(settings.get("curl_exit", 0))
