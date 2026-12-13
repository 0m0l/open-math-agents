"""Offline interlock for a frozen admission rollback. Never authorizes a live write."""
import base64
import hashlib
import json
from pathlib import Path
import re
import sqlite3
import sys
from contextlib import closing


def require(condition):
    if not condition:
        raise ValueError("hold")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs))
    return result


def receipts(db):
    # LEFT joins make a missing blob, submission or live queue row a hard failure.
    require(not db.execute("SELECT 1 FROM sub_reserve WHERE state IS NOT 'done' LIMIT 1").fetchone())
    require(not db.execute("""SELECT 1 FROM sub_queue q LEFT JOIN sub_receipts r USING(seq)
        WHERE r.seq IS NULL OR r.submission IS NOT q.submission LIMIT 1""").fetchone())
    require(not db.execute("""SELECT 1 FROM sub_taken t LEFT JOIN sub_receipts r USING(seq)
        LEFT JOIN sub_queue q USING(seq) WHERE t.handle IS NOT r.handle OR t.path IS NOT r.path
        OR t.sha256 IS NOT r.sha256 OR q.state IS NULL OR q.state='rejected' LIMIT 1""").fetchone())
    require(not db.execute("""SELECT 1 FROM sub_claim_files f LEFT JOIN sub_claim_ids i USING(claim)
        LEFT JOIN sub_queue q USING(seq) WHERE i.claim IS NULL OR q.seq IS NULL LIMIT 1""").fetchone())
    prev = "0" * 64
    last = ""
    for i, row in enumerate(db.execute("""SELECT r.*, b.size, b.content, b.git_blob AS blob_id,
        s.handle AS actor, s.received_at AS stamped, s.signature, s.manifest, s.agent, s.model, q.landed_at,
        (SELECT group_concat(claim) FROM (SELECT claim FROM sub_claim_files f WHERE f.seq=r.seq ORDER BY claim)) AS history,
        EXISTS(SELECT 1 FROM sub_taken t WHERE t.seq=r.seq) AS taken, s.state AS mode,
        q.state, q.landed_sha, q.credit, q.attempts, q.reason, q.claim, q.claim_until
        FROM sub_receipts r LEFT JOIN sub_blobs b USING(sha256)
        LEFT JOIN sub_submissions s ON s.id=r.submission LEFT JOIN sub_queue q USING(seq)
        ORDER BY r.seq"""), 1):
        r = dict(row)
        require(i == r["seq"] and r["prev_hash"] == prev and last <= r["received_at"])
        last = r["received_at"]
        line = "r1 {seq} {received_at} {handle} {path} {git_blob} {sha256} {submission} {sig_digest} {prev_hash}".format(**r)
        prev = digest(line.encode())
        require(prev == r["entry_hash"] and r["actor"] == r["handle"] and r["stamped"] == last)
        raw = r.pop("content").encode()
        require(len(raw) == r["size"] and digest(raw) == r["sha256"])
        require(hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest() == r["blob_id"] == r["git_blob"])
        sig = r.pop("signature").strip().splitlines()
        require(sig[0] == "-----BEGIN SSH SIGNATURE-----" and sig[-1] == "-----END SSH SIGNATURE-----")
        require(digest(base64.b64decode("".join(sig[1:-1]), validate=True)) == r["sig_digest"])
        manifest = r.pop("manifest")
        require("file {path} {git_blob} {sha256}".format(**r) in manifest.splitlines())
        require("handle "+r["handle"] in manifest.splitlines())
        require("agent "+r["agent"] in manifest.splitlines() and "model "+r["model"] in manifest.splitlines())
        nonce, = [line[6:] for line in manifest.splitlines() if line.startswith("nonce ")]
        require(digest((r["handle"]+" "+nonce).encode())[:24] == r["submission"])
        require(db.execute("SELECT 1 FROM sub_nonces WHERE handle=? AND nonce=?", (r["handle"], nonce)).fetchone())
        r["history"] = set(r["history"].split(",")) if r["history"] else set()
        require(bool(r["taken"]) == (r["state"] in ("queued", "claimed", "landed")))
        if r["state"] in ("claimed", "landed"):
            require(r["claim"] in r["history"])
        if r["state"] == "landed":
            require(re.fullmatch("[a-f0-9]{40}", r["landed_sha"]) and int(r["landed_sha"], 16))
            require(r["landed_at"] and r["claim_until"] is None and r["credit"] == "ok")
        r["manifest_hash"] = digest(manifest.encode())
        require((r["mode"] == "shadow" and r["state"] is None) or
                (r["mode"] == "live" and r["state"] in ("queued", "claimed", "landed", "rejected")))
        yield r


def snapshot(path):
    path = path.resolve(strict=True)
    require(all(not Path(str(path)+suffix).exists() for suffix in ("-wal", "-journal", "-shm")))
    with closing(sqlite3.connect(path.resolve().as_uri()+"?mode=ro&immutable=1", uri=True)) as db:
        db.execute("PRAGMA trusted_schema=OFF")
        db.row_factory = sqlite3.Row
        # Include submissions with zero new receipts (duplicates still consume nonces).
        for table, order in (("sub_nonces", "handle, nonce"), ("sub_submissions", "id")):
            h = hashlib.sha256()
            for row in db.execute(f"SELECT * FROM {table} ORDER BY {order}"):
                h.update(json.dumps(dict(row), sort_keys=True).encode()+b"\n")
            yield h.digest()
        # Match an independent, append-only observation of every claim, including
        # short-lived and empty ones. No intermediate attempt may silently vanish.
        h = hashlib.sha256()
        for row in db.execute("""SELECT i.claim, i.at, f.seq FROM sub_claim_ids i
                LEFT JOIN sub_claim_files f USING(claim) ORDER BY i.claim, f.seq"""):
            h.update((json.dumps(list(row), separators=(",", ":"), ensure_ascii=False)+"\n").encode())
        yield h.hexdigest()
        yield from receipts(db)


def check(before, current, record, pin):
    raw = record.read_bytes()
    require(digest(raw) == pin)
    a = json.loads(raw, object_pairs_hook=unique)
    require(a["format"] == "oma-frozen-v1" and a["epoch"] == a["current_epoch"])
    require(re.fullmatch("[0-9a-f]{64}", a["epoch"]) and int(a["epoch"], 16))
    require(a["previous"] == file_digest(before) and a["current"] == file_digest(current))
    for k in ("writers_fenced", "intake_fenced", "cleanup_fenced", "priority_reconciled",
              "signatures_verified", "inventory_complete", "capacity_safe", "remote_idle"):
        require(a[k] is True)
    for k in ("policy", "restore_policy", "inventory", "priority_evidence"):
        require(re.fullmatch("[0-9a-f]{64}", a[k]) and int(a[k], 16))
    require(a["inventory"] == a["current_inventory"] and type(a["other_pending"]) is int and a["other_pending"] == 0)
    require(a["policy"] != a["restore_policy"])
    require(a["phase"] in ("drain", "restore"))
    expected = a["policy"] if a["phase"] == "drain" else a["restore_policy"]
    require(a["workers"] and isinstance(a["workers"], dict) and set(a["workers"].values()) == {expected})
    require(sorted(a["workers"]) == a["expected_workers"] and all(a["workers"]))
    head = [0, "0"*64]
    pending, settled = set(), set()
    first, second = snapshot(before), snapshot(current)
    for _ in range(2):
        require(next(first) == next(second))
    require(next(first) == a["initial_claims"] and next(second) == a["current_claims"])
    for old, new in zip(first, second, strict=True):
        head = [old["seq"], old["entry_hash"]]
        for k in ("entry_hash", "mode", "manifest_hash"):
            require(old[k] == new[k])
        require(old["history"] <= new["history"])
        if old["state"] not in ("queued", "claimed"):
            require(old == new)
            continue
        key = str(old["seq"])
        require(min(new["attempts"], old["attempts"]) >= 0)
        if new["state"] in ("queued", "claimed"):
            require(new["landed_sha"] is None and new["credit"] is None)
            pending.add(key)
            continue
        require(new["state"] == "landed" and new["credit"] == "ok")
        require(re.fullmatch("[a-f0-9]{40}", new["landed_sha"]) and int(new["landed_sha"], 16))
        require(a["published"][key] == [new["entry_hash"], new["git_blob"], new["landed_sha"]])
        settled.add(key)
    require(head == a["checkpoint"] and set(a["published"]) == settled)
    require(a["previous"] == file_digest(before) and a["current"] == file_digest(current))
    if pending:
        require(a["phase"] == "drain")
        return "HOLD_PENDING"
    return "DRAIN_RECONCILED" if a["phase"] == "drain" else "RESTORE_RECONCILED"


if __name__ == "__main__":
    try:
        _, first, latest, attestation, anchor = sys.argv
        decision = check(Path(first), Path(latest), Path(attestation), anchor)
    except Exception:
        decision = "HOLD"
    print(decision)
    sys.exit(2 if decision.startswith("HOLD") else 0)
