"""Build F's durable, journal-only adapter to Build C (both switches default off).

The caller owns the publisher lock and supplies confirmed remote refs and the
time they were observed. This module never fetches, pushes, scans pending site
receipts, or withdraws credit. Failed rows remain independent retry items.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import time
import uuid

OID = re.compile(r"[0-9a-f]{40}")
PATH = re.compile(r"(?:proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean")
RECEIPT = re.compile(r"Receipt: ([1-9][0-9]*) (\S+) ([A-Za-z0-9-]{1,39}) ([0-9a-f]{64})")
MAIN_REF = "refs/oma-publisher/main"
MAX_JOURNALS = 256
MAX_PENDING = 100000
MAX_RECEIPTS = 2000
MAX_OBJECT = 64_000_000
EMPTY_TREE = "4b825dc642cb6eb9a060e54bf8d69288fbee4904"


class Hold(RuntimeError):
    """Fixed diagnostics only: transport exceptions may contain credentials."""


def enabled():
    return (os.environ.get("OMA_PUBLISHER_MIRROR") == "1"
            and os.environ.get("OMA_MIRROR_FINAL_CREDIT") == "1"
            and os.environ.get("OMA_MAIN_WRITER") == "sole-publisher")


def git(repo, *args):
    result = subprocess.run(["git", "--no-lazy-fetch", "-C", str(repo), *args],
                            env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
                            capture_output=True, timeout=15)
    if result.returncode:
        raise Hold("local finalization evidence unavailable")
    return result.stdout


def load_tool(name):
    path = Path(__file__).with_name(name + ".py")
    spec = importlib.util.spec_from_file_location("publisher_" + name, path)
    if spec is None or spec.loader is None:
        raise Hold("finalization interface unavailable")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def object_bytes(repo, kind, oid, limit=MAX_OBJECT):
    size = int(git(repo, "cat-file", "-s", oid).strip())
    if not 0 <= size <= limit:
        raise Hold("finalization object exceeds its bound")
    data = git(repo, "cat-file", kind, oid)
    if len(data) != size:
        raise Hold("incomplete finalization object")
    return data


def site_receipts(repo, journal, *, db=None):
    """One pending item per site lane row, including malformed rows held locally.

    The journal's claim:seq binds each Receipt trailer to its own claim, even
    when the publisher combined several claims into one site commit.
    """
    if not git(repo, "ls-tree", journal, "--", "group.json").strip():
        # An empty parentless genesis contains no receipts and no earlier
        # history to skip. Any other missing journal document remains held.
        if git(repo, "show", "-s", "--format=%T %P", journal).decode().split() == [EMPTY_TREE]:
            return []
        raise Hold("publisher journal document unavailable")
    body = json.loads(object_bytes(repo, "blob", journal + ":group.json", 4_000_000))
    if body.get("version") == 1:
        return []
    if (body.get("version") != 2 or not isinstance(body.get("lanes"), list)
            or len(body["lanes"]) > 10000 or not OID.fullmatch(str(body.get("base", "")))
            or not OID.fullmatch(str(body.get("tip", "")))):
        raise Hold("invalid publisher journal")
    result, messages = [], {}
    for position, lane in enumerate(body["lanes"]):
        if not isinstance(lane, list) or len(lane) != 4:
            raise Hold("invalid publisher journal lane")
        if lane[0] != "site":
            continue
        _, key, _, commit = lane
        row = {"_hold": True, "_journal": journal, "_position": position}
        try:
            match = re.fullmatch(r"(c[0-9]{1,64}):([1-9][0-9]{0,17})", key)
            if not match or not OID.fullmatch(commit):
                raise Hold("invalid journal receipt identity")
            claim, seq = match[1], int(match[2])
            if seq > 9007199254740991:
                raise Hold("invalid journal receipt number")
            row.update(seq=seq, claim=claim, commit=commit)
            if commit not in messages:
                messages[commit] = object_bytes(repo, "commit", commit, 4_000_000).decode().split("\n\n", 1)[1]
            lines = [line for line in messages[commit].splitlines()
                     if line.startswith("Receipt:") and line.split()[1:2] == [str(seq)]]
            receipt = RECEIPT.fullmatch(lines[0]) if len(lines) == 1 else None
            if not receipt or not PATH.fullmatch(receipt[2]):
                raise Hold("journal receipt attribution unavailable")
            path, handle, entry = receipt[2], receipt[3], receipt[4]
            entry_fields = git(repo, "ls-tree", commit, "--", path).decode().strip().split()
            if (len(entry_fields) != 4 or entry_fields[0] not in ("100644", "100755")
                    or entry_fields[1] != "blob" or entry_fields[3] != path):
                raise Hold("journal receipt blob unavailable")
            blob = entry_fields[2]
            sha256 = hashlib.sha256(object_bytes(repo, "blob", blob)).hexdigest()
            row = dict(seq=seq, path=path, blob=blob, commit=commit, sha256=sha256,
                       handle=handle, entryHash=entry, claim=claim)
            # queue_journal starts at the confirmed remote receipt ref. This
            # field was published atomically with main, so it survives runner
            # loss even before the push reply/SQLite write. Never infer it from
            # main ancestry or an older journal without this field.
            if body.get('push_confirmed_main') == body['tip'] == commit:
                row['push_confirmed_main'] = commit
            if db is not None:
                add_confirmation(db, row)
        except Exception:
            # Keep this one receipt held while the other entries can progress.
            pass
        result.append((f"{journal}:{position}", row))
    return result


def database(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    db = sqlite3.connect(path, timeout=5)
    db.execute("PRAGMA synchronous=FULL")
    db.execute("PRAGMA max_page_count=65536")  # At most 256 MiB with the standard page size.
    db.executescript("""
        CREATE TABLE IF NOT EXISTS meta(key TEXT PRIMARY KEY, value TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS scans(id INTEGER PRIMARY KEY, next TEXT NOT NULL, stop TEXT);
        CREATE TABLE IF NOT EXISTS pending(key TEXT PRIMARY KEY, payload TEXT NOT NULL,
                                           tried REAL NOT NULL DEFAULT 0);
        CREATE TABLE IF NOT EXISTS push_confirmations(push_confirmed_main TEXT PRIMARY KEY);
    """)
    return db


def record_push(repo, main):
    """Cache an exact main tip from a successful push or live observation.

    Capture even while credit is off. Cached refs, planned tips and ancestry
    alone are never evidence; callers must supply a remote confirmation.
    New lane receipts also carry this evidence on the remote receipt ref,
    atomically with main; that journal is replayable without this SQLite cache.
    """
    if os.environ.get("OMA_PUBLISHER_MIRROR") != "1":
        return
    if not OID.fullmatch(str(main)):
        raise Hold("invalid main push confirmation")
    try:
        db = database(Path(repo) / ".git/publisher-finalization.sqlite3")
        try:
            with db:
                db.execute("INSERT OR IGNORE INTO push_confirmations VALUES(?)", (main,))
        finally:
            db.close()
    except sqlite3.Error:
        # The publisher retries RuntimeError with a fixed diagnostic. SQLite
        # failures must not terminate recovery or retire its staged attempt.
        raise Hold("publisher confirmation storage unavailable") from None


def add_confirmation(db, row):
    confirmed = db.execute("SELECT push_confirmed_main FROM push_confirmations WHERE push_confirmed_main=?",
                           (row.get("commit"),)).fetchone()
    if confirmed:
        row["push_confirmed_main"] = confirmed[0]


def queue_journal(db, repo, journal, deadline):
    """Queue oldest journal first, retaining a durable cursor within each interval."""
    previous = db.execute("SELECT value FROM meta WHERE key='journal'").fetchone()
    previous = previous[0] if previous else None
    if journal != previous:
        if previous:
            git(repo, "merge-base", "--is-ancestor", previous, journal)
        if db.execute("SELECT count(*) FROM scans").fetchone()[0] >= MAX_JOURNALS:
            raise Hold("publisher journal recovery backlog is full")
        with db:
            db.execute("INSERT INTO scans(next,stop) VALUES(?,?)", (journal, previous))
            db.execute("INSERT OR REPLACE INTO meta VALUES('journal',?)", (journal,))
    scanned = 0
    for scan_id, tip, stop in db.execute("SELECT id,next,stop FROM scans ORDER BY id").fetchall():
        if scanned >= MAX_JOURNALS or time.monotonic() >= deadline:
            break
        interval = git(repo, "rev-list", "--first-parent", "--reverse", f"--max-count={MAX_PENDING + 1}",
                       tip, *(["^" + stop] if stop else [])).decode().splitlines()
        if len(interval) > MAX_PENDING:
            raise Hold("publisher journal interval exceeds its bound")
        for current in interval:
            if scanned >= MAX_JOURNALS or time.monotonic() >= deadline:
                return scanned
            try:
                parents = git(repo, "show", "-s", "--format=%P", current).decode().split()
                if parents != ([stop] if stop else []):
                    raise Hold("invalid publisher journal parent")
                rows = site_receipts(repo, current, db=db)
                count = db.execute("SELECT count(*) FROM pending").fetchone()[0]
                if count + len(rows) > MAX_PENDING:
                    raise Hold("finalization pending queue is full")
                with db:
                    db.executemany("INSERT OR IGNORE INTO pending(key,payload) VALUES(?,?)",
                                   [(key, json.dumps(row, separators=(",", ":"))) for key, row in rows])
                    if current == tip:
                        db.execute("DELETE FROM scans WHERE id=?", (scan_id,))
                    else:
                        db.execute("UPDATE scans SET stop=? WHERE id=?", (current, scan_id))
                stop = current
                scanned += 1
            except Exception:
                return scanned  # Never queue a later interval ahead of unread history.
    return scanned


def sync_index(repo, main, observed_at, send, *, db=None):
    """Persist before sending; accepted partial deltas retain their identity."""
    if db is None:
        db = database(Path(repo) / '.git/publisher-finalization.sqlite3')
        try:
            return sync_index(repo, main, observed_at, send, db=db)
        finally:
            db.close()
    saved = db.execute("SELECT value FROM meta WHERE key='index_delta'").fetchone()
    bodies = json.loads(saved[0]) if saved else None
    if not 0 <= time.time() - observed_at <= 1800:
        raise Hold("main observation is stale")
    answer = send({"action": "main_state"})
    state = answer.get("state") if isinstance(answer, dict) and answer.get("ok") is True else None
    if not isinstance(state, dict):
        raise Hold("complete main index unavailable")
    if bodies:
        first = bodies[0]
        own = state.get('syncId') == first['syncId']
        if state.get('pending'):
            if not own or state['pending'] != first['commit']:
                raise Hold('another main index sync is pending')
        else:
            # Complete state means our delta finished, was superseded, or never
            # started. Replan even when base is unchanged: a rejected first
            # chunk may carry an observation too old to ever be accepted.
            # An accepted partial sync above keeps its exact identity/payload.
            with db:
                db.execute("DELETE FROM meta WHERE key='index_delta'")
            bodies = None
        if bodies:
            # An accepted chunk can have lost its response. The server sequence
            # is authoritative; remaining chunks are retried with identical bytes.
            seq = state.get('seq', 0) if own else 0
            if type(seq) is not int or not 0 <= seq < len(bodies):
                raise Hold('invalid main index sync position')
            for body in bodies[seq:]:
                confirm_chunk(send, body)
            with db:
                db.execute("DELETE FROM meta WHERE key='index_delta'")
            # A later U needs its own bounded delta on the next observation.
            return first['commit'] == main
    if state.get('pending'):
        raise Hold('another main index sync is pending')
    bodies = index_delta(repo, main, observed_at, state)
    with db:
        db.execute("INSERT OR REPLACE INTO meta VALUES('index_delta',?)",
                   (json.dumps(bodies, separators=(',', ':')),))
    for body in bodies:
        confirm_chunk(send, body)
    with db:
        db.execute("DELETE FROM meta WHERE key='index_delta'")
    return True


def confirm_chunk(send, body):
    result = send(body)
    if not isinstance(result, dict) or result.get("ok") is not True or result.get("result") != "ok":
        raise Hold("main index synchronization unconfirmed")


def index_delta(repo, main, observed_at, state):
    """Publish only a bounded delta from an existing complete index; never fetch.

    Initial loads, divergent history and another sync's partial state belong to
    main-index recovery. They hold finalization without resetting that state.
    """
    if (not isinstance(state, dict) or state.get("pending")
            or not OID.fullmatch(str(state.get("commit", "")))):
        raise Hold("complete main index unavailable")
    base = state["commit"]
    if base != main:
        # First-parent membership, not merely ancestry, is the index delta rule.
        chain = git(repo, "rev-list", "--first-parent", "--max-count=10002", main).decode().splitlines()
        if base not in chain or chain.index(base) > 10000:
            raise Hold("main index delta is not a bounded first-parent interval")
    sync = load_tool("main_sync")
    # An already-expired blob budget disables all explicit blob fetching, even
    # if a misconfigured checkout retained promisor configuration. Local trees
    # still yield the exact delta; unavailable lengths remain unknown.
    if sync.delta_calls(str(repo), main, base) > 9:
        raise Hold("main index delta exceeds its call bound")
    _, _, added, removed = sync.plan(str(repo), main, base, end=1)
    observed = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(observed_at))
    bodies = sync.chunks(main, base, added, removed, "publisher_" + uuid.uuid4().hex,
                         observed, facts=sync.facts(str(repo), main, end=1))
    if len(bodies) > 9:
        raise Hold("main index delta exceeds its call bound")
    return bodies


def reconcile(repo, main, journal, *, observed_at, state_dir=None, checkpoint=None, send=None, finalize=None, sync=None):
    """Called after each confirmed push and at restart/observations, outside locks.

    Returns counts only. Never raise raw provider errors. The durable Git journal
    is authoritative; SQLite records incremental scan positions and retry rows.
    A crash after FINAL and before deletion replays that same idempotent receipt.
    """
    if not enabled():
        return {"disabled": True, "finalized": 0, "pending": 0}
    outcome = {"finalized": 0, "pending": 0, "held": False}
    db = None
    try:
        if not OID.fullmatch(str(main)) or not OID.fullmatch(str(journal)):
            raise Hold("confirmed publisher refs unavailable")
        if (git(repo, "rev-parse", MAIN_REF).decode().strip() != main
                or git(repo, "rev-parse", "--is-shallow-repository").strip() != b"false"):
            raise Hold("complete confirmed publisher history unavailable")
        directory = Path(state_dir) if state_dir is not None else Path(repo) / ".git"
        checkpoint = Path(checkpoint) if checkpoint is not None else directory / 'publisher-finalized.cursor'
        db = database(directory / "publisher-finalization.sqlite3")
        if not db.execute("SELECT value FROM meta WHERE key='journal'").fetchone() and checkpoint.exists():
            previous = checkpoint.read_text().strip()
            if not OID.fullmatch(previous):
                raise Hold("invalid finalization checkpoint")
            git(repo, "merge-base", "--is-ancestor", previous, journal)
            with db:
                db.execute("INSERT INTO meta VALUES('journal',?)", (previous,))
        deadline = time.monotonic() + 45
        queue_journal(db, repo, journal, deadline)
        # Sweep in journal order, then numeric lane position, advancing past
        # held rows independently of the finalized checkpoint. Fix each sweep's
        # upper bound so new arrivals cannot postpone old retries indefinitely.
        saved = db.execute("SELECT value FROM meta WHERE key='receipt_scan'").fetchone()
        after, through = json.loads(saved[0]) if saved else (0, 0)
        if not db.execute("SELECT 1 FROM pending WHERE rowid>? AND rowid<=? LIMIT 1",
                          (after, through)).fetchone():
            after = 0
            through = db.execute("SELECT coalesce(max(rowid),0) FROM pending").fetchone()[0]
        pending = db.execute("SELECT rowid,key,payload FROM pending WHERE rowid>? AND rowid<=? "
                             "ORDER BY rowid LIMIT ?", (after, through, MAX_RECEIPTS)).fetchall()
        if pending:
            if finalize is None or send is None:
                interface = load_tool("accept_mirror")
                finalize = finalize or interface.finalize_landed
                send = send or interface.post
            synced = (sync(repo, main, observed_at, send) if sync else
                      sync_index(repo, main, observed_at, send, db=db))
            if not synced:
                raise Hold("main index synchronization unconfirmed")
            refreshed = {}
            for position, key, raw in pending:
                if time.monotonic() >= deadline:
                    break
                row = json.loads(raw)
                with db:
                    db.execute("UPDATE pending SET tried=? WHERE key=?", (time.time(), key))
                    db.execute("INSERT OR REPLACE INTO meta VALUES('receipt_scan',?)",
                               (json.dumps([position, through]),))
                if row.get("_hold"):
                    # Missing local objects may arrive on the next bundle refresh.
                    # A malformed receipt stays held; neither condition poisons peers.
                    source = row.get("_journal")
                    try:
                        if source not in refreshed:
                            refreshed[source] = dict(site_receipts(repo, source, db=db))
                        row = refreshed[source].get(key, row)
                        if row.get("_hold"):
                            continue
                        with db:
                            db.execute("UPDATE pending SET payload=? WHERE key=?", (json.dumps(row), key))
                    except Exception:
                        continue
                if row.get("push_confirmed_main") != row.get("commit"):
                    # Also upgrade pending rows queued before confirmation (or
                    # before this journal field existed), without replaying scans.
                    add_confirmation(db, row)
                    if row.get("push_confirmed_main") != row.get("commit"):
                        continue
                    with db:
                        db.execute("UPDATE pending SET payload=? WHERE key=?", (json.dumps(row), key))
                try:
                    result = finalize([row], main, repo=str(repo), main_ref=MAIN_REF, send=send)
                    results = result.get("results") if isinstance(result, dict) else None
                    final = (isinstance(result, dict) and result.get("ok") is True and not result.get("disabled")
                             and isinstance(results, list) and len(results) == 1
                             and results[0].get("seq") == row["seq"] and results[0].get("status") == "final"
                             and type(results[0].get("updated")) is int and results[0]["updated"] in (0, 1))
                    if final:
                        with db:
                            db.execute("DELETE FROM pending WHERE key=?", (key,))
                        outcome["finalized"] += 1
                except Exception:
                    pass  # Per-receipt isolation; retry on the next observation.
        outcome["pending"] = db.execute("SELECT count(*) FROM pending").fetchone()[0]
        outcome["held"] = bool(outcome["pending"] or db.execute("SELECT count(*) FROM scans").fetchone()[0])
        if not outcome['held']:
            # Advance only over a fully finalized prefix. A crash before this
            # atomic write replays identical receipts; FINAL is idempotent.
            temporary = checkpoint.with_suffix('.new')
            with temporary.open('w') as stream:
                stream.write(journal + '\n')
                stream.flush()
                os.fsync(stream.fileno())
            temporary.replace(checkpoint)
    except Exception:
        outcome["held"] = True
        if db is not None:
            try:
                outcome["pending"] = db.execute("SELECT count(*) FROM pending").fetchone()[0]
            except sqlite3.Error:
                pass
    finally:
        if db is not None:
            db.close()
    return outcome
