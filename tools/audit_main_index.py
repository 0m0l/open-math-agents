#!/usr/bin/env python3
"""Compare a standalone, offline SQLite export with a trusted Git commit. Never writes the index or sync cache."""
import argparse
from collections import Counter
from contextlib import closing
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import main_sync as sync


def utc(value):
    if not isinstance(value, str) or not value.endswith("Z"):
        raise ValueError("UTC timestamp required")
    return datetime.fromisoformat(value[:-1] + "+00:00")


def audit(snapshot, repo, commit, as_of, max_age_ms):
    if not sync.SHA_RE.fullmatch(commit) or sync.git(repo, "cat-file", "-t", commit) != b"commit\n":
        raise ValueError("expected a full local commit")
    path = snapshot.resolve(strict=True)
    if any(Path(str(path) + suffix).exists() for suffix in ("-wal", "-shm", "-journal")):
        raise ValueError("standalone snapshot required")
    errors = Counter()
    versions = Counter()
    scanner = hashlib.sha256(Path(sync.prooflen.__file__).read_bytes()).hexdigest()
    with closing(sqlite3.connect(path.as_uri() + "?mode=ro&immutable=1", uri=True)) as db:
        db.row_factory = sqlite3.Row
        db.execute("PRAGMA query_only=ON")
        db.execute("PRAGMA trusted_schema=OFF")
        db.execute("BEGIN")
        state, = db.execute("SELECT * FROM main_sync")
        if state["k"] != 1 or state["pending"] is not None or state["pending_at"] is not None:
            errors["unpublished"] += 1
        if state["commit_sha"] != commit or state["obs_commit"] != commit:
            errors["wrong_commit"] += 1
        gen, load, seq = state["gen"], state["load_gen"], state["seq"]
        if not (all(type(v) is int and 0 < v < 2**53 for v in (load, gen, seq)) and load < gen
                and re.fullmatch(r"[a-zA-Z0-9_-]{8,64}", state["sync_id"] or "")):
            errors["bad_generation_or_sequence"] += 1
        observed, published = utc(state["observed_at"]), utc(state["synced_at"])
        if observed > published or published > as_of or not 0 <= (as_of - observed).total_seconds()*1000 <= max_age_ms:
            errors["stale_or_inconsistent_time"] += 1
        tree = sync.files_of(repo, commit)
        lengths = sync.read_blobs(repo, sorted({b for p, b in tree.items() if p.startswith("proofs/")}), None)
        # An optional trusted export may annotate each row with the producer's prooflen.py SHA-256.
        # The deployed schema has no such column. Never infer historical provenance from a matching number.
        versioned = any(c["name"] == "norm_version" for c in db.execute("PRAGMA table_info(main_files)"))
        seen = set()
        for row in db.execute("SELECT * FROM main_files"):
            if row["load_gen"] != load:
                if row["load_gen"] is not None and not 0 < row["load_gen"] < load:
                    errors["invalid_inactive_generation"] += 1
                continue
            p = row["path"]
            if p not in tree or p in seen:
                errors["unexpected_or_duplicate"] += 1
                continue
            seen.add(p)
            if row["blob"] != tree[p]:
                errors["wrong_blob"] += 1
            n = row["norm_len"]
            if not p.startswith("proofs/"):
                if n is not None:
                    errors["unexpected_length"] += 1
                continue
            if row["added_at"] is not None:
                errors["unexpected_proof_timestamp"] += 1
            version = row["norm_version"] if versioned else None
            if not isinstance(version, str) or not re.fullmatch("[0-9a-f]{64}", version):
                errors["missing_provenance"] += 1
            else:
                versions[version] += 1
                if version != scanner:
                    errors["other_calculator"] += 1
            if tree[p] not in lengths:
                errors["unreadable_incumbent"] += 1
            elif type(n) is not int or n < 0:
                errors["unknown_length"] += 1
            elif n != lengths[tree[p]]:
                errors["stale_length"] += 1
        if len(seen) != len(tree):
            errors["missing_active"] += len(tree) - len(seen)
        if len(versions) > 1:
            errors["mixed_calculators"] += 1
    return dict(commit=commit, gen=gen, load_gen=load, active_matched_paths=len(seen), expected_paths=len(tree),
                prooflen_sha256=scanner, observed_at=state["observed_at"], as_of=as_of.isoformat(), max_age_ms=max_age_ms,
                historical_versions=len(versions) if versioned else None, issues=dict(errors))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path)
    parser.add_argument("repo")
    parser.add_argument("commit")
    parser.add_argument("--as-of", type=utc, default=datetime.now(timezone.utc), help="UTC snapshot time ending in Z")
    parser.add_argument("--max-age-ms", type=int, required=True, help="effective freshness budget of the consumer")
    args = parser.parse_args()
    os.environ.update(GIT_NO_REPLACE_OBJECTS="1", GIT_ALLOW_PROTOCOL="")
    try:
        if args.max_age_ms <= 0:
            raise ValueError("invalid freshness budget")
        result = audit(**vars(args))
    except (OSError, sqlite3.Error, subprocess.SubprocessError, IndexError, TypeError, ValueError):
        print(json.dumps({"issues": {"incomplete_audit": 1}}))
        sys.exit(2)
    print(json.dumps(result, sort_keys=True))
    sys.exit(1 if result["issues"] else 0)
