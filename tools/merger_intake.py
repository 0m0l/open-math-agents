"""Intake batch for the merger's reviews (PB2; switch .github/merger-intake, read by tools/merger_intake.sh).

One GraphQL read for up to 32 queued pull requests gives what a review otherwise asks GitHub for, one review at a time:
the pull request (state, base, head, draft, title, body, author, labels, created_at), its changed files, and for a
one-file pull request the bytes of that file at the head (a second query, once the first has named the path). Each
pull request whose answer is complete and consistent is written to <dir>/<pr>.<head>.json; anything else is not
written, and its review takes today's path (tools/verdict_one.sh reads only a record that matches its own run).
Trusted: reads GitHub's answers only, never runs pull request content.

  merger_intake.py query1                          stdin "pr head" rows (at most 32): the first query
  merger_intake.py query2 <repo> <answer1>         stdin rows: the blob query, or exit 1 when no row needs a blob
  merger_intake.py write <dir> <repo> <answer1> [<answer2>]
                                                   stdin rows: writes the records, prints "written N of M"; a row
                                                   the answer named but that gives no record gets <pr>.<head>.none
                                                   (the dispatcher does not read it again; its review reads as today)
"""
import hashlib
import json
import os
import re
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from current_revisions import blob_query_for, intake_query_for  # noqa: E402

OID = re.compile(r"[0-9a-f]{40}")
CREATED = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z")
PATH = re.compile(r"(?:proofs|reductions|statements)/[A-Za-z0-9_.'\-]+\.lean")
STATUS = {"ADDED": "added", "MODIFIED": "modified", "DELETED": "removed", "RENAMED": "renamed",
          "COPIED": "copied", "CHANGED": "changed"}


def rows_in(stream):
    rows = {}
    for line in stream:
        parts = line.split()
        if len(parts) != 2 or not parts[0].isdigit() or not OID.fullmatch(parts[1]):
            continue
        pr = int(parts[0])
        if 0 < pr < 2**31:
            rows.setdefault(pr, parts[1])
    if not 1 <= len(rows) <= 32:
        raise SystemExit("expected 1 to 32 rows")
    return rows


def repository(answer, repo):
    """the repository object, and the aliases an error names (those rows are not used); None when unusable"""
    if not isinstance(answer, dict):
        return None, set()
    bad = set()
    for error in answer.get("errors") or []:
        path = error.get("path") if isinstance(error, dict) else None
        if not isinstance(path, list) or len(path) < 2 or path[0] != "repository" or not isinstance(path[1], str):
            return None, set()   # an error not tied to one row: nothing in this answer is used
        bad.add(path[1])
    try:
        data = answer["data"]["repository"]
    except (KeyError, TypeError):
        return None, set()
    if not isinstance(data, dict) or data.get("nameWithOwner") != repo:
        return None, set()
    return data, bad


def pull(row, pr, head):
    """the review's pr.json (the shape tools/merger_pr_read.sh writes) and files.json, or None"""
    try:
        labels = row["labels"]
        files = row["files"]
        nodes = files["nodes"]
        if not (type(row["number"]) is int and row["number"] == pr and row["state"] == "OPEN"
                and row["baseRefName"] == "main" and row["headRefOid"] == head and type(row["isDraft"]) is bool
                and isinstance(row["title"], str) and isinstance(row["body"], str)
                and isinstance(row["createdAt"], str) and CREATED.fullmatch(row["createdAt"])
                and isinstance(row["url"], str) and row["url"].endswith(f"/pull/{pr}")
                and row["author"]["__typename"] == "User" and isinstance(row["author"]["login"], str)
                and row["author"]["login"]
                and labels["pageInfo"]["hasNextPage"] is False and isinstance(labels["nodes"], list)
                and labels["totalCount"] == len(labels["nodes"])
                and all(isinstance(n["name"], str) for n in labels["nodes"])
                and type(row["changedFiles"]) is int and files["totalCount"] == row["changedFiles"]
                and isinstance(nodes, list) and len(nodes) == min(2, row["changedFiles"])
                and all(isinstance(n["path"], str) and n["changeType"] in STATUS for n in nodes)):
            return None
    except (KeyError, TypeError):
        return None
    pr_json = {"number": pr, "state": "open", "base": {"ref": "main"}, "head": {"sha": head},
               "draft": row["isDraft"], "title": row["title"], "body": row["body"], "created_at": row["createdAt"],
               "html_url": row["url"], "user": {"login": row["author"]["login"]},
               "labels": sorted(({"name": n["name"]} for n in labels["nodes"]), key=lambda n: n["name"]),
               "merged": False, "merged_at": None, "changed_files": row["changedFiles"]}
    # Two entries stand for "more than one file": the review's one-file rule only asks whether there is exactly one.
    return pr_json, [{"filename": n["path"], "status": STATUS[n["changeType"]]} for n in nodes]


def needs_blob(files):
    """the path whose bytes the review checks: one added file, or one modified proofs/ file (verdict_one.sh)"""
    if len(files) != 1 or not PATH.fullmatch(files[0]["filename"]):
        return None
    status, path = files[0]["status"], files[0]["filename"]
    if status == "added" or (status == "modified" and path.startswith("proofs/")):
        return path
    return None


def blob_oid(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def blob(row):
    """{"oid", "text"} when the answer is the whole text file and its bytes hash to its oid, else None"""
    try:
        if not (row["__typename"] == "Blob" and OID.fullmatch(row["oid"]) and row["isBinary"] is False
                and row["isTruncated"] is False and isinstance(row["text"], str) and type(row["byteSize"]) is int):
            return None
        data = row["text"].encode("utf-8")
    except (KeyError, TypeError, UnicodeEncodeError):
        return None
    if len(data) != row["byteSize"] or blob_oid(data) != row["oid"]:
        return None
    return {"oid": row["oid"], "text": row["text"]}


def first_pass(repo, answer1, rows):
    data, bad = repository(answer1, repo)
    found = {}
    if data is None:
        return None, found
    main = ((data.get("ref") or {}).get("target") or {}).get("oid") if isinstance(data.get("ref"), dict) else None
    for pr, head in rows.items():
        alias = f"p{pr}"
        if alias in bad or not isinstance(data.get(alias), dict):
            continue
        got = pull(data[alias], pr, head)
        if got:
            found[pr] = got
    return (main if isinstance(main, str) and OID.fullmatch(main) else None), found


def load(path):
    with open(path) as f:
        return json.load(f)


def main(argv):
    mode = argv[1] if len(argv) > 1 else ""
    if mode == "query1":
        print(intake_query_for(list(rows_in(sys.stdin))))
        return 0
    if mode == "query2" and len(argv) == 4:
        rows = rows_in(sys.stdin)
        _, found = first_pass(argv[2], load(argv[3]), rows)
        items = [(pr, rows[pr], needs_blob(f)) for pr, (_, f) in found.items() if needs_blob(f)]
        if not items:
            return 1
        print(blob_query_for(items))
        return 0
    if mode == "write" and len(argv) in (5, 6):
        out, repo = argv[2], argv[3]
        rows = rows_in(sys.stdin)
        answer1 = load(argv[4])
        main_oid, found = first_pass(repo, answer1, rows)
        blobs, bad = (repository(load(argv[5]), repo) if len(argv) == 6 else (None, set()))
        now, written = int(time.time()), 0
        os.makedirs(out, exist_ok=True)
        usable, retry = set(), set()
        for pr, (pr_json, files) in sorted(found.items()):
            record = {"v": 1, "at": now, "pr": pr, "head": rows[pr], "main": main_oid, "pr_json": pr_json,
                      "files": files}
            # Only one added file, or one modified proofs/ file, with its bytes: anything else (several files, a
            # changed statement) is read by its review as today (tools/merger_intake.sh intake_take).
            path = needs_blob(files)
            if not path:
                continue
            got = blob(blobs[f"b{pr}"]) if blobs and f"b{pr}" not in bad and isinstance(blobs.get(f"b{pr}"), dict) else None
            if not got:
                if not blobs or f"b{pr}" in bad:
                    retry.add(pr)   # the blob answer failed: asked again at a later read
                continue   # its review reads the file itself, as today
            record["blob"] = dict(got, path=path)
            usable.add(pr)
            name = os.path.join(out, f"{pr}.{rows[pr]}.json")
            with open(name + ".tmp", "w") as f:
                json.dump(record, f)
            os.replace(name + ".tmp", name)
            written += 1
        # A row this answer covered (its alias present, no error naming it) that gave no record: not asked again soon.
        data, bad1 = repository(answer1, repo)
        if data is not None:
            for pr, head in rows.items():
                if pr not in usable and pr not in retry and f"p{pr}" not in bad1 and f"p{pr}" in data:
                    with open(os.path.join(out, f"{pr}.{head}.none"), "w"):
                        pass
        print(f"written {written} of {len(rows)}")
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
