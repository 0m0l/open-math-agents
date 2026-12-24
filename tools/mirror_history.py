#!/usr/bin/env python3
"""Validate one bounded GitHub commits page and keep only LIVE's first parents.

Usage: python3 -I tools/mirror_history.py LIVE INPUT_JSON
No fetches or Git graph walks: the caller supplies at most 100 commits from
GET /repos/{owner}/{repo}/commits?sha=LIVE&per_page=100. That endpoint may include
merged branch commits; adjacency in its response does not establish ancestry.
An incomplete chain is useful positive evidence, never proof of absence.
"""

from datetime import datetime
import json
from pathlib import Path
import re
import sys


SHA = re.compile(r"[0-9a-f]{40}\Z")
DATE = re.compile(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:Z|[+-]\d{2}:\d{2})\Z")
MAX_COMMITS = 100


def sha(value):
    if not isinstance(value, str) or not SHA.fullmatch(value):
        raise ValueError("invalid commit SHA")
    return value


def first_parents(live, page):
    """Return validated metadata reachable by parent[0], with a coverage flag."""
    sha(live)
    if not isinstance(page, list) or not 1 <= len(page) <= MAX_COMMITS:
        raise ValueError("expected a nonempty commits page of at most 100 entries")
    by_sha = {}
    for item in page:
        if not isinstance(item, dict):
            raise ValueError("invalid commit entry")
        key = sha(item.get("sha"))
        if key in by_sha:
            raise ValueError("duplicate commit SHA")
        by_sha[key] = item
    if live not in by_sha:
        raise ValueError("LIVE is missing from the commits page")

    chain, visited = [], set()
    current = live
    while current in by_sha:
        if current in visited:
            raise ValueError("first-parent cycle")
        visited.add(current)
        item = by_sha[current]
        commit = item.get("commit")
        parents = item.get("parents")
        if not isinstance(commit, dict) or not isinstance(parents, list):
            raise ValueError("missing commit metadata or parents")
        message = commit.get("message")
        if not isinstance(message, str) or "\0" in message:
            raise ValueError("invalid commit message")
        parent_shas = []
        for parent in parents:
            if not isinstance(parent, dict):
                raise ValueError("invalid parent entry")
            parent_shas.append(sha(parent.get("sha")))
        committer = commit.get("committer")
        date = committer.get("date") if isinstance(committer, dict) else None
        if not isinstance(date, str) or not DATE.fullmatch(date):
            raise ValueError("invalid committer date")
        try:
            stamp = int(datetime.fromisoformat(date.replace("Z", "+00:00")).timestamp())
        except (ValueError, OverflowError, OSError) as exc:
            raise ValueError("invalid committer date") from exc
        chain.append({"sha": current, "parents": parent_shas, "message": message, "time": stamp})
        if not parent_shas:
            return {"commits": chain, "complete": True}
        current = parent_shas[0]
    return {"commits": chain, "complete": False}


def main():
    if len(sys.argv) != 3:
        print("usage: mirror_history.py LIVE INPUT_JSON", file=sys.stderr)
        return 2
    try:
        page = json.loads(Path(sys.argv[2]).read_text(encoding="utf-8"))
        result = first_parents(sys.argv[1], page)
    except (OSError, UnicodeError, ValueError) as exc:
        # Commit messages are untrusted; never include their contents in errors.
        reason = str(exc) if type(exc) is ValueError else "could not read commits JSON"
        print(f"mirror history: {reason}", file=sys.stderr)
        return 1
    print(json.dumps(result, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
