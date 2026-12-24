#!/usr/bin/env python3
"""GitHub's REST answers for the lanes' tests, made from the bare repository $STUB_ORIGIN: installed as `gh` on PATH.
Each call is a line of $STUB_LOG. $STUB_LIE changes one answer: files (a changed file left out of a comparison), tree (a
wrong folder id), history (a commit left out), head (one of the pull request's left out), side (the same, one that its merge brought), late (main's tip as it was before), blob (other bytes), refuse (HTTP 429, Retry-After), low (few calls left)."""
import base64
import json
import os
import re
import subprocess
import sys

ORIGIN, LIE, args = os.environ["STUB_ORIGIN"], os.environ.get("STUB_LIE", ""), sys.argv[1:]
path = next((a for a in args if a.startswith("repos/")), "")
with open(os.environ["STUB_LOG"], "a") as log:
    log.write(path + "\n")


def git(*a, raw=False):
    r = subprocess.run(["git", "--git-dir", ORIGIN, *a], capture_output=True)
    if r.returncode:
        answer(404, {"message": "Not Found"})
    return r.stdout if raw else r.stdout.decode().strip()


def answer(code, body, extra=""):
    text = json.dumps(body)
    if code >= 400:
        sys.stdout.write(f"HTTP/2.0 {code} X\r\n{extra}\r\n{text}")
        sys.exit(1)
    if "--jq" in args:
        text = subprocess.run(["jq", "-r", args[args.index("--jq") + 1]], input=text, capture_output=True, text=True).stdout
    left = 100 if LIE == "low" else 14000
    sys.stdout.write((f"HTTP/2.0 200 OK\r\nX-RateLimit-Limit: 15000\r\nX-RateLimit-Remaining: {left}\r\n{extra}\r\n" if "-i" in args else "") + text)
    sys.exit(0)


def files(a, b):
    rows = []
    for line in git("diff", "--raw", "--no-abbrev", "--no-renames", a, b).split("\n"):
        if line:
            meta, name = line.split("\t")
            _, _, old, new, st = meta.split()
            row = {"filename": name, "status": {"A": "added", "M": "modified", "D": "removed"}[st], "sha": old if st == "D" else new}
            if st == "A" and not os.environ.get("STUB_NO_PATCH"):
                body = git("cat-file", "blob", new, raw=True).decode().split("\n")
                row["patch"] = f"@@ -0,0 +1,{len(body) - 1} @@\n" + "\n".join("+" + x for x in body[:-1])
            rows.append(row)
    return rows


if LIE == "refuse":
    answer(429, {"message": "rate limited"}, "Retry-After: 900\r\n")
route = re.sub(r"^repos/[^/]+/[^/]+/", "", path)
page = int((re.search(r"[?&]page=([0-9]+)", route) or [0, 1])[1])
size = int(os.environ.get("STUB_COMMITS") or 100)
most = int(os.environ.get("STUB_FILES") or 300)
if m := re.fullmatch(r"git/ref/(.+)", route):
    oid = git("rev-parse", f"refs/{m[1]}^{{commit}}")
    if LIE == "late" and m[1] == "heads/main":
        oid = git("rev-parse", "refs/heads/main~2")
    answer(200, {"ref": f"refs/{m[1]}", "object": {"type": "commit", "sha": oid}})
if m := re.match(r"compare/([0-9a-f]{40})\.\.\.([0-9a-f]{40})", route):
    a, b = m[1], m[2]
    base = git("merge-base", a, b)
    oids = git("rev-list", "--reverse", "--topo-order", b, "^" + a).split()
    if (LIE == "history" or LIE == "head" and b != git("rev-parse", "refs/heads/main")) and len(oids) > 1:
        del oids[0]
    if LIE == "side":
        oids = [oid for oid in oids if oid != git("rev-parse", b + "^2")] if len(git("rev-list", "--parents", "-n1", b).split()) == 3 and b != git("rev-parse", "refs/heads/main") else oids
    commits = []
    for oid in oids[(page - 1) * size:page * size]:
        t, p, an, ae, ad, cn, ce, cd = git("show", "-s", "--format=%T%x00%P%x00%an%x00%ae%x00%at%x00%cn%x00%ce%x00%ct", oid).split("\0")
        iso = lambda s: subprocess.run(["date", "-u", "-d", "@" + s, "+%Y-%m-%dT%H:%M:%SZ"], capture_output=True, text=True).stdout.strip()
        msg = git("cat-file", "commit", oid, raw=True).decode().split("\n\n", 1)[1].rstrip("\n")
        commits.append({"sha": oid, "parents": [{"sha": x} for x in p.split()], "commit": {
            "author": {"name": an, "email": ae, "date": iso(ad)}, "committer": {"name": cn, "email": ce, "date": iso(cd)},
            "message": msg, "tree": {"sha": "1" * 40 if LIE == "tree" else t}, "verification": {"payload": None, "signature": None}}})
    changed = files(base, b) if page == 1 else []
    if LIE == "files":
        changed = changed[1:]
    answer(200, {"status": "identical" if a == b else "ahead" if base == a else "behind" if base == b else "diverged",
                 "total_commits": len(oids), "commits": commits, "files": changed[:most], "merge_base_commit": {"sha": base}})
if m := re.match(r"pulls/([0-9]+)/files", route):
    head = git("rev-parse", f"refs/pull/{m[1]}/head")
    rows = files(git("merge-base", "refs/heads/main", head), head)
    answer(200, rows[(page - 1) * 100:page * 100])
if m := re.fullmatch(r"tarball/([0-9a-f]{40})", route):
    data = subprocess.run(["git", "--git-dir", ORIGIN, "archive", "--format=tar.gz", "--prefix=o-r-x/", m[1]], capture_output=True).stdout
    sys.stdout.buffer.write(data[:len(data) // 2] if LIE == "cut" else data)
    sys.exit(0)
if m := re.fullmatch(r"git/trees/([0-9a-f]{40})", route):
    rows = [x.split("\t") for x in git("ls-tree", m[1]).split("\n")]
    answer(200, {"sha": m[1], "truncated": False, "tree": [dict(zip(("mode", "type", "sha"), a.split()), path=b) for a, b in rows]})
if m := re.fullmatch(r"git/blobs/([0-9a-f]{40})", route):
    data = b"other\n" if LIE == "blob" else git("cat-file", "blob", m[1], raw=True)
    answer(200, {"encoding": "base64", "content": base64.b64encode(data).decode()})
answer(404, {"message": f"no such route: {route}"})
