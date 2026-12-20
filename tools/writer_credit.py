"""Settle durable writer credits through the existing idempotent credit path.

Two transports, chosen by OMA_CREDIT_BATCH (the bulk credit switch of tools/credit_batch.py, off by default):
- off (today): one tools/credit.sh call per claimed row, 32 rows a pass, one acknowledgement statement per credit.
- on (Phase C1b): the claimed rows go chunk by chunk (CHUNK = 30): each chunk is prepared by credit.sh (CREDIT_PREPARE:
  the same ownership and source checks, nothing sent), sent through credit_batch (one call to /api/verdict/batch with
  per-item answers; the server's batch_disabled answer falls back to the single endpoint, item by item), and the rows
  whose own item the site acknowledged are acknowledged in the store (one statement per chunk; one per item on the
  single fallback, as each answer comes), over one persistent connection, before the next chunk starts. The GitHub
  inputs (the pull request, its file and the merged file itself) are read in bulk, 100 rows per GraphQL query, so
  credit.sh reads nothing from GitHub for them. The pass stops starting work it cannot finish before SEND_SECONDS.
  Round 7: the claim comes in the store's queue order (037_credit_queue.sql: claim_credit_queue); the rows the pass did
  not start are released in their place and the failed ones deferred with a growing delay, so the order across passes
  lives in the store. Without 037, the bulk switch runs the per-row path (the switch-off behaviour).
  Round 8: GitHub is read only for the rows the pass can start (READ_AHEAD, then more only while the rows read are
  mostly ones that read nothing more); a released row cools down RELEASE_COOLDOWN seconds in its place; the oldest
  OLDEST_SLOW rows that need a read go ahead of the fast ones; and the queue is used only with EXECUTE on all of it.

Claim size (OMA_WRITER_CREDIT_CLAIM, 1..500, read only with the switch on): 32 with the switch off; BULK_CLAIM with it
on. The store caps it again (035 effective_limits: 32 unless the sole publisher is in use, then
publisher_limits.credit_claim_batch, 500).
"""
from concurrent.futures import ThreadPoolExecutor, wait
from datetime import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import uuid

sys.path.insert(0, str(Path(__file__).resolve().parent))
import credit_batch
from credit_retries import RATE_FLOOR, batch_inputs, credit_acknowledged, kill_session, run_capped, session_members  # noqa: F401
from writer_admission import OID, literal, persistent, store

# Today's claim, kept exactly while the bulk switch is off.
SERIAL_CLAIM = 32
# The bulk claim. 400 = 14 chunks of credit_batch.MAX_ITEMS (30), sent one after the other (a few seconds each), well
# inside the 5-minute claim lease (claim_credit) and the 130 s the callers give this process (merger_loop.sh,
# writer_publish.py hand_off_credit); below the store's cap of 500 (credit_claim_batch), so a full claim never depends
# on that cap; and its GitHub inputs stay 4 GraphQL reads of 100 pull requests. One pass every 20 s then drains up to
# 72k credits an hour, far above Phase C's 2-3k/h, so a backlog after an outage clears in minutes.
BULK_CLAIM = 400
MAX_CLAIM = 500
# Pull requests per GraphQL read (credit_retries.batch_inputs: one alias per pull request).
INPUT_CHUNK = 100
# Round 1: the pass works chunk by chunk (prepare, send, acknowledge CHUNK rows, then the next), never "prepare all 400
# first": credit.sh can take ~3 s a row when it must read GitHub, and the callers kill the pass at 130 s. Every GitHub
# read, preparation and site call ends by SEND_SECONDS after the start (their own timeouts are cut to it); no new chunk
# starts unless the longest chunk so far (CHUNK_ESTIMATE before the first) still fits. What is left after that is
# released to the store's queue in its place (round 7; before, it stayed claimed until its 5-minute lease ended). The
# acknowledgements of what was sent come after, within
# the 130 s (psql answers in ms; each statement is given 8 s, and a lost session is reopened once).
CHUNK = credit_batch.MAX_ITEMS
SEND_SECONDS = 90
CHUNK_ESTIMATE = 20
PREPARE_SECONDS = 60
# A GraphQL read's own timeout (credit_retries.batch_inputs, merged_sources).
GRAPHQL_SECONDS = 15
# Round 2: the send and its acknowledgement are reserved out of the preparation time. Preparation ends at the reserve
# point, deadline - (the least a send needs: credit_batch.BATCH_MIN_SECONDS for a chunk, SINGLE_SECONDS for a single
# once the server's batch switch is known to be off) - ACK_SECONDS; the items ready then are sent, and a row still
# being prepared is stopped (its process group killed) and left to its lease. Before, preparation could use the whole
# 90 s, and a chunk prepared through the slow path finished after the last moment a send could start: 0 rows settled.
ACK_SECONDS = 5
# Round 10: a read group after the first starts only if, once its reads end (at worst), this long is still left before
# the reserve point for preparing rows. The reserve point moves with the server's batch switch (unknown: 55 s, off:
# 65 s, on: 75 s of SEND_SECONDS 90), so the round 9 check (a CHUNK_ESTIMATE chunk before the deadline, 1 s before the
# reserve point) let a second group start at 24 s with the switch unknown and read until 54 s: ~1 s left to prepare, a
# pass that credited nothing, and rows started in that second counted failed and deferred. 10 s is about one slow row's
# preparation (credit.sh, 3-10 s) or a whole chunk of fast rows.
PREP_MIN_SECONDS = 10
# Round 2: a row without its merged file read in bulk (merged_sources) prepares through credit.sh's REST read and
# ledger_entry.py's raw read, 16-22 s when GitHub is slow; it gets at most this long, so one stuck read cannot hold a
# worker for PREPARE_SECONDS. Rows whose file was read in bulk are prepared first
# (round 5: across the whole claim, NO_SOURCE_PER_PASS).
FALLBACK_SECONDS = 25
# Round 3: while this pass does not know the server's batch switch, the first send may be a batch call the server
# answers batch_disabled, and then a single (SINGLE_SECONDS): the reserve covers both (BATCH_MIN_SECONDS for the batch
# call, then SINGLE_SECONDS + ACK_SECONDS = 25 s). Before, an unknown switch reserved only a batch call's 10 s + 5 s:
# with the switch off, the pass learned it with less than the 20 s a single needs left, and settled 0 rows, pass after
# pass. The switch a pass learned is kept for the next passes (MODE_FILE in the merger's root) for MODE_SECONDS, so a
# pass knows it from its start.
MODE_FILE = 'credit-batch-mode'
MODE_SECONDS = 600
# Round 4: what credit.sh's preparation writes in <payload>.ledger once the row's ledger step is done; a payload
# without it (no ledger line yet, or an older credit.sh) is not sent.
LEDGER_DONE = ('written', 'not_needed')
# Round 5: a row whose merged file has no checked local copy (merged_sources) may need credit.sh's REST read and
# ledger_entry.py's raw read: up to FALLBACK_SECONDS of a worker, and it may still end unsent (no time for its ledger
# line). The pass prepares the rows with a checked local copy first, across the whole claim (not just within a chunk),
# and at most this many of the others: 30 unreadable rows at the head of a claim no longer use up the pass while the
# 370 rows behind them never start. The rest is released in its place (round 7).
NO_SOURCE_PER_PASS = CHUNK
# Round 6 picked those NO_SOURCE_PER_PASS rows from a state file in the root (a cursor and per-row tries); rounds 5-7
# showed every such client-side order starves some rows (a state file lost at each handover, rows counted as tried
# before they started, new rows always ahead of retries). Round 7: the order is the store's (037_credit_queue.sql).
# claim_credit_queue returns the claim in queue order, (place, id), where a row's place is its next_attempt_at before
# the claim (round 8: or the place a released row kept, credit.place). A claimed row this pass did not start (not
# prepared, or prepared and not sent) is released in its place (release_credit; round 8: due again after
# RELEASE_COOLDOWN, not at once). A row that was started and failed (no item, a refusal, owed, unconfirmed, a
# transport error) goes behind: due again after min(5 min x 2^tries, 6 h) (defer_credit), so the rows behind it come
# first next pass, and a row is never dropped. New rows (placed at their creation) queue behind older due retries, and
# a deferred row comes back behind them: plain FIFO by place. No share is reserved for never-tried rows: a row waits at
# most for the rows placed before it, which are each tried (or released, keeping only their place) within
# (rows ahead / NO_SOURCE_PER_PASS) passes, and a failed one then moves behind it; a reserved share would be a second
# order beside the store's. Of the NO_SOURCE_PER_PASS slots, at most REST_PER_PASS go to rows without GraphQL inputs
# (chosen while the slots are filled, so every slot is prepared).
# A row whose tries reach HOLD_TRIES, or whose first failure is HOLD_SECONDS old, raises an ALERT line (stderr, the
# caller's log) on each failed try, and is listed in UNRESOLVED_FILE (rewritten each pass from unresolved_credits). It
# is never dropped: deferred at most 6 h at a time, until it is acknowledged.
# credit_stop (035 admission 'full'): these rows are unacknowledged PR-lane credits, so they count, with no time limit,
# as before: they are credits still owed, the cap is 5000 (in_use), and a held row is reported.
# Without 037 (the four functions), or (round 8) without EXECUTE on any of them, a bulk pass runs the per-row path,
# exactly as with the switch off.
# Round 8: claim_credit picks by next_attempt_at, so a released row, cooling down, is claimed again behind the rows that
# fell due before its cooldown ended (new rows and retries of up to RELEASE_COOLDOWN later), then prepared in its place
# (ahead of them, once in the same claim). This is the price of not reading it again every pass.
REST_PER_PASS = 4
UNRESOLVED_FILE = 'credit-unresolved'
HOLD_TRIES = 6
HOLD_SECONDS = 24 * 3600
UNRESOLVED_LIMIT = 1000
# Round 8: GitHub reads only for the rows this pass can start. Before, read_inputs read the whole claim (4 + 4 GraphQL
# queries for 400 rows) every pass, the pass started at most NO_SOURCE_PER_PASS rows that need a read (REST_PER_PASS
# when every read failed) and released the rest due at once, so the next pass read them all again: about 720 queries
# an hour for a few rows' progress. Now the claim is read in queue order, READ_AHEAD rows first (the slots and a
# margin, one query), then INPUT_CHUNK rows at a time only while fewer than READ_AHEAD of the rows read need a read
# (the rest read nothing more from GitHub and are started, so each further query buys progress). The rows not read are
# released unstarted, like the rest. GraphQL queries per pass: 1 when every read fails (merged_sources asks nothing
# without inputs), 2 when the first rows need a read; more only with fast rows to start.
# The trade-off (round 9): rows that read nothing more (fast rows) are read, and so started, only once
# fewer than READ_AHEAD rows that need a read are ahead of them in the claim. Rows without GraphQL inputs (REST-only:
# every read of them failed) start at most REST_PER_PASS a pass, and the rows a pass released are claimed again only
# after RELEASE_COOLDOWN. So fast rows behind about 380 REST-only rows wait about 81-86 minutes (some 85 passes of 4)
# before a pass reads them; they do wait.
READ_MARGIN = 10
READ_AHEAD = NO_SOURCE_PER_PASS + READ_MARGIN
# Round 8: a released row (not started) keeps its place but is claimed again only after this cooldown (release_credit,
# 037: 60 s, the SQL's constant). Before, it was due at once, so a pass every 20 s claimed and read it again.
RELEASE_COOLDOWN = 60
# Round 8: rows that need no read went first, always: under a steady load of fast rows, the time ran out before any
# row that needs a read and the oldest of them never started (released in its place, pass after pass). Now the
# OLDEST_SLOW oldest (by place) rows that need a read go first, ahead of the fast ones (within NO_SOURCE_PER_PASS and
# REST_PER_PASS), so the oldest such row starts in the first pass that claims and reads it with fewer than
# OLDEST_SLOW such rows ahead of it. A claimed row whose place is PLACE_ALERT_SECONDS old raises one ALERT line a pass.
OLDEST_SLOW = 4
PLACE_ALERT_SECONDS = 2 * 3600
QUEUE_FUNCTIONS = ('claim_credit_queue(uuid,integer)', 'release_credit(bigint,uuid,timestamptz)',
                   'defer_credit(bigint,uuid)', 'unresolved_credits(integer,interval)')
STAMP = re.compile(r'[0-9]{4}-[0-9]{2}-[0-9]{2}[T ][0-9]{2}:[0-9]{2}:[0-9]{2}(\.[0-9]{1,6})?'
                   r'([+-][0-9]{2}(:[0-9]{2})?)?')

def bulk_on():
    return os.environ.get('OMA_CREDIT_BATCH') == '1'


def claim_size():
    """The bulk claim (OMA_WRITER_CREDIT_CLAIM, 1..MAX_CLAIM, else BULK_CLAIM). With the switch off the variable is
    ignored (round 7): today's claim, SERIAL_CLAIM, exactly."""
    if not bulk_on():
        return SERIAL_CLAIM
    value = os.environ.get('OMA_WRITER_CREDIT_CLAIM', '')
    if re.fullmatch(r'[1-9][0-9]{0,3}', value):
        return min(int(value), MAX_CLAIM)
    return BULK_CLAIM


def queue_ready():
    """Round 7: whether the store has 037's queue (QUEUE_FUNCTIONS) and (round 8) this role may run all of it: 'ready',
    'missing' (037 not applied) or 'denied' (no EXECUTE on one of them). One statement, before the bulk pass opens its
    session; anything but 'ready' runs the per-row path, exactly as with the switch off. Before round 8 a role without
    the grant failed every pass (claim_credit_queue: permission denied) and credited nothing."""
    names = [f"to_regprocedure('merger_handoff.{name}')" for name in QUEUE_FUNCTIONS]
    present = ' AND '.join(f'{name} IS NOT NULL' for name in names)
    allowed = ' AND '.join(f"coalesce(has_function_privilege({name}, 'EXECUTE'), false)" for name in names)
    return store(f"SELECT CASE WHEN NOT ({present}) THEN 'missing' WHEN NOT ({allowed}) THEN 'denied' "
                 "ELSE 'ready' END;")


def stamp_seconds(text):
    """Epoch seconds of a store timestamp (STAMP: row_to_json's ISO form, or psql's), any fraction length."""
    text = str(text)
    match = STAMP.fullmatch(text)
    if match is None:
        raise ValueError('invalid store timestamp')
    zone = match.group(2) or '+00:00'
    if len(zone) == 3:
        zone += ':00'
    return datetime.fromisoformat(text[:10] + 'T' + text[11:19] + zone).timestamp() + float(match.group(1) or 0)


def claim(token, size=SERIAL_CLAIM, queue=False):
    """claim_credit's rows (in id order); queue: claim_credit_queue's, the same claim in queue order, each row with its
    place (next_attempt_at before the claim) and failed tries (round 7)."""
    function = 'claim_credit_queue' if queue else 'claim_credit'
    output = store(f'SELECT row_to_json(c) FROM merger_handoff.{function}({literal(token)}::uuid, {int(size)}) c;')
    rows = [json.loads(line) for line in output.splitlines()]
    for row in rows:
        if (type(row['id']) is not int or row['id'] < 1 or type(row['pr']) is not int or not 0 < row['pr'] < 10**9
                or not OID.fullmatch(row['head']) or not OID.fullmatch(row['merge'])):
            raise ValueError('invalid durable credit record')
        if queue and (row.get('place') is not None and not STAMP.fullmatch(str(row['place']))
                      or type(row.get('tries', 0)) is not int):
            raise ValueError('invalid durable credit record')
    return rows


def credit_env(row, inputs, work, source=None):
    env = dict(os.environ, CREDIT_RETRY_FILE=os.devnull)
    for name in ('CREDIT_PR', 'CREDIT_FILES', 'MERGE_SHA', 'CREDIT_SOURCE_BLOB', 'CREDIT_SOURCE_FILE'):
        env.pop(name, None)
    if inputs is None:
        env.update(CREDIT_EXPECT_HEAD=row['head'], CREDIT_EXPECT_MERGE=row['merge'])
    else:
        pr, files = inputs
        pr_file, files_file = Path(work) / 'pr.json', Path(work) / 'files.json'
        pr_file.write_text(json.dumps(pr))
        files_file.write_text(json.dumps(files))
        env.update(CREDIT_PR=str(pr_file), CREDIT_FILES=str(files_file), MERGE_SHA=row['merge'])
        env.pop('CREDIT_EXPECT_HEAD', None)
        env.pop('CREDIT_EXPECT_MERGE', None)
        if source is not None and len(files) == 1 and files[0].get('filename') == source[0]:
            # The merged file read in bulk (merged_sources): credit.sh sends it (CREDIT_SOURCE_FILE, checked against
            # CREDIT_SOURCE_BLOB) instead of reading the merge commit from the REST API, and ledger_entry.py reads it
            # from base/<path> in this work directory instead of raw.githubusercontent.com.
            path, blob, data = source
            copy = Path(work) / 'base' / path
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_bytes(data)
            env.update(CREDIT_SOURCE_BLOB=blob, CREDIT_SOURCE_FILE=str(copy))
    return env


def settle(root, row, inputs, deadline=None):
    """credit.sh for one row (the per-row path). r8: with deadline (time.monotonic()), the row ends by it: credit.sh is
    cut at the time left (60 s at most) and its own GitHub reads end by it (CREDIT_DEADLINE); none starts within a
    second of it."""
    seconds = 60 if deadline is None else min(60, deadline - time.monotonic())
    if seconds < 1:
        return False
    with TemporaryDirectory(prefix='writer-credit-', dir=root) as work:
        env = credit_env(row, inputs, work)
        if deadline is not None:
            env['CREDIT_DEADLINE'] = str(int(time.time() + seconds))
        try:
            # (r10: in a session of its own, killed whole at its time (run_capped): subprocess.run's timeout killed
            # credit.sh only, and its git, gh, curl or python read on)
            result = run_capped(['bash', root / 'base/tools/credit.sh', str(row['pr'])], seconds, cwd=work, env=env)
        except (OSError, subprocess.SubprocessError):
            return False
        return credit_acknowledged(result)


def prepare(root, row, inputs, deadline=None, source=None):
    """The row's credit item exactly as credit.sh would send it (CREDIT_PREPARE), or None. Ends by deadline; a row
    without its merged file read in bulk (the slow GitHub path) gets at most FALLBACK_SECONDS.

    Round 4: credit.sh hands the payload over (whole, by a rename) only after the row's ledger line is written, or is
    not needed (no LEDGER_FILE), and says which in <payload>.ledger first. The row is sent only with both: a ledger
    step that had no time, failed or was stopped at this cap leaves no item, and the row stays claimed for a later pass
    (lib/ledgercore.ts holds a reduction's points back only from its line). With the merged file checked locally the
    ledger step reads no network and always runs; without it, it gets the time left before this cap
    (CREDIT_PREPARE_UNTIL_US, epoch microseconds, less a second). A payload handed over before a kill at the cap
    still counts: its ledger step was done."""
    cap = PREPARE_SECONDS if source is not None else FALLBACK_SECONDS
    seconds = cap if deadline is None else min(cap, deadline - time.monotonic())
    if seconds < 1:
        return None
    with TemporaryDirectory(prefix='writer-credit-', dir=root) as work:
        env = credit_env(row, inputs, work, source)
        payload = Path(work) / 'payload.json'
        env.update(OMA_CREDIT_BATCH='1', CREDIT_PREPARE=str(payload),
                   CREDIT_PREPARE_UNTIL_US=str(int((time.time() + seconds) * 1_000_000)))
        try:
            try:
                result = run_capped(['bash', root / 'base/tools/credit.sh', str(row['pr'])], seconds, cwd=work, env=env)
                if result.returncode:
                    return None
            except subprocess.TimeoutExpired:
                pass   # stopped at the cap: the payload counts if it was handed over (after its ledger step)
            marker = payload.with_name(payload.name + '.ledger')
            if not payload.is_file() or not marker.is_file() or marker.read_text().strip() not in LEDGER_DONE:
                return None
            item = json.loads(payload.read_text())
        except (OSError, ValueError, subprocess.SubprocessError):
            return None
        return item if isinstance(item, dict) and item.get('pr') == row['pr'] else None


def acknowledge(ids, token):
    """Acknowledge these claimed credits in one statement. The ids the store acknowledged (still claimed by us)."""
    ids = sorted(set(ids))
    if not ids:
        return set()
    if any(type(item) is not int or item < 1 for item in ids):
        raise ValueError('invalid durable credit id')
    output = store(f"SELECT a.i FROM unnest(ARRAY[{','.join(map(str, ids))}]::bigint[]) AS a(i) "
                   f'WHERE merger_handoff.acknowledge_credit(a.i, {literal(token)}::uuid) ORDER BY a.i;')
    acknowledged = {int(line) for line in output.split()}
    if not acknowledged <= set(ids):
        raise ValueError('unexpected acknowledgement')
    return acknowledged


def release(rows, token):
    """Round 7: these claimed rows were not started in this pass: each keeps its place (release_credit), in one
    statement; round 8: due again after RELEASE_COOLDOWN. The number released (still claimed by us)."""
    rows = sorted({row['id']: row for row in rows}.values(), key=lambda row: row['id'])
    if not rows:
        return 0
    if any(type(row['id']) is not int or row['id'] < 1 for row in rows):
        raise ValueError('invalid durable credit id')
    places = []
    for row in rows:
        place = row.get('place')
        if place is not None and not STAMP.fullmatch(str(place)):
            raise ValueError('invalid durable credit place')
        places.append('NULL' if place is None else f"'{place}'")
    output = store(f"SELECT count(*) FROM unnest(ARRAY[{','.join(str(row['id']) for row in rows)}]::bigint[], "
                   f"ARRAY[{','.join(places)}]::timestamptz[]) AS a(i, p) "
                   f'WHERE merger_handoff.release_credit(a.i, {literal(token)}::uuid, a.p);')
    return int(output or 0)


def defer(ids, token):
    """Round 7: these claimed rows were tried and failed: each goes behind, due after min(5 min x 2^tries, 6 h)
    (defer_credit), in one statement. {id: (tries, first failure, next try, held)} for the rows deferred; held: tries
    reached HOLD_TRIES or the first failure is HOLD_SECONDS old (the store's clock)."""
    ids = sorted(set(ids))
    if not ids:
        return {}
    if any(type(item) is not int or item < 1 for item in ids):
        raise ValueError('invalid durable credit id')
    output = store(f'SELECT json_build_array(a.i, d.tries, d.first_failed_at, d.next_attempt_at, '
                   f'd.tries >= {HOLD_TRIES} OR d.first_failed_at <= statement_timestamp() '
                   f"- interval '{HOLD_SECONDS} seconds') "
                   f"FROM unnest(ARRAY[{','.join(map(str, ids))}]::bigint[]) AS a(i), "
                   f'LATERAL merger_handoff.defer_credit(a.i, {literal(token)}::uuid) AS d ORDER BY a.i;')
    deferred = {}
    for line in output.splitlines():
        item, tries, first, after, held = json.loads(line)
        if item not in ids or type(tries) is not int:
            raise ValueError('unexpected deferral')
        deferred[item] = (tries, first, after, held is True)
    return deferred


def unresolved(root):
    """Round 7: rewrite UNRESOLVED_FILE from the store (unresolved_credits): one line per held row, oldest first failure
    first: id, PR, failed tries, first failed try, next try (the store's times). At most UNRESOLVED_LIMIT lines."""
    output = store(f"SELECT json_build_array(u.id, u.pr, u.tries, u.first_failed_at, u.next_attempt_at) "
                   f"FROM merger_handoff.unresolved_credits({HOLD_TRIES}, interval '{HOLD_SECONDS} seconds') AS u "
                   f'LIMIT {UNRESOLVED_LIMIT};')
    lines = []
    for line in output.splitlines():
        item, pr, tries, first, after = json.loads(line)
        if type(item) is not int or type(pr) is not int or type(tries) is not int:
            raise ValueError('unexpected unresolved credit')
        lines.append(f'{item} {pr} {tries} {first} {after}\n')
    write_whole(root / UNRESOLVED_FILE, ''.join(lines))
    return len(lines)


def inputs_for(rows, deadline=None, report=None):
    """r7: deadline (time.monotonic()) ends every GraphQL read, the seal chains' included; report["throttled"] when
    GitHub throttled one (credit_retries.batch_inputs): then no further chunk is read."""
    by_number = {str(row['pr']).encode('ascii'): (row['head'], row['merge']) for row in rows}
    numbers = list(by_number)
    if len(numbers) <= INPUT_CHUNK:
        return batch_inputs(numbers, exact=by_number, deadline=deadline, report=report)
    inputs = {}
    for start in range(0, len(numbers), INPUT_CHUNK):
        if report is not None and report.get('throttled'):
            break
        part = numbers[start:start + INPUT_CHUNK]
        inputs.update(batch_inputs(part, exact={number: by_number[number] for number in part}, deadline=deadline,
                                   report=report))
    return inputs


SOURCE_PATH = re.compile(r"(proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean")


# r8: GitHub's own word that it throttles (an HTTP 403 or 429, "rate limit"): the merged files' read then counts as
# throttled. A read that timed out or failed otherwise is "no answer", as before (credit.sh reads that file itself).
SOURCE_THROTTLED = re.compile(r'HTTP (403|429)|rate limit', re.I)


def throttled_answer(output):
    """r8: a GraphQL answer (a finished `gh api graphql`) GitHub throttled: HTTP 403 or 429, "rate limit", a
    RATE_LIMITED error, or fewer than RATE_FLOOR points left."""
    if output.returncode:
        return bool(SOURCE_THROTTLED.search((getattr(output, 'stderr', b'') or b'').decode('utf-8', 'replace')
                                            + ' ' + (output.stdout or b'').decode('utf-8', 'replace')))
    try:
        response = json.loads(output.stdout)
        errors = response.get('errors') if isinstance(response, dict) else None
        if isinstance(errors, list) and any(isinstance(e, dict) and e.get('type') == 'RATE_LIMITED' for e in errors):
            return True
        return response['data']['rateLimit']['remaining'] < RATE_FLOOR
    except (ValueError, KeyError, TypeError, AttributeError):
        return False


def merged_sources(rows, inputs, deadline=None, report=None):
    """The merged file of each row with GraphQL inputs, read for up to INPUT_CHUNK rows in one GraphQL query (the blob
    at <merge>:<path>): {number: (path, blob id, bytes)}, kept only when the bytes hash to the blob id. Everything else
    (no answer, a binary or truncated blob, a hash that differs) is left out, and credit.sh reads GitHub for it as
    before. This replaces credit.sh's REST read of the merge commit and ledger_entry.py's raw.githubusercontent read.
    r8: a read GitHub throttled (throttled_answer: HTTP 429 or 403, RATE_LIMITED, too few points) is not "no answer":
    report["throttled"] is set and no further chunk is read (the caller then sends none of the rows to credit.sh's REST
    reads)."""
    repo = os.environ.get('REPO', '')
    wanted = []
    for row in rows:
        number = str(row['pr']).encode('ascii')
        entry = inputs.get(number)
        if entry is None or len(entry[1]) != 1:
            continue
        path = entry[1][0].get('filename', '')
        if SOURCE_PATH.fullmatch(path) and OID.fullmatch(row['merge']):
            wanted.append((number, path, row['merge']))
    if not wanted or not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', repo):
        return {}
    owner, name = repo.split('/')
    found = {}
    for start in range(0, len(wanted), INPUT_CHUNK):
        part = wanted[start:start + INPUT_CHUNK]
        variables = {'owner': owner, 'name': name}
        variables.update({f'e{i}': f'{merge}:{path}' for i, (_, path, merge) in enumerate(part)})
        query = ('query($owner:String!,$name:String!,' + ','.join(f'$e{i}:String!' for i in range(len(part)))
                 + '){ rateLimit{remaining} repository(owner:$owner,name:$name){ nameWithOwner '
                 + ' '.join(f's{i}:object(expression:$e{i}){{ ... on Blob {{ oid text isBinary isTruncated }} }}'
                            for i in range(len(part))) + ' }}')
        # (r7: within the reads' deadline, as the inputs' reads)
        seconds = GRAPHQL_SECONDS if deadline is None else min(GRAPHQL_SECONDS, deadline - time.monotonic())
        if seconds < 1:
            break
        try:
            output = run_capped(['bash', '-c', 'gh api graphql --input -'], seconds,
                                input=json.dumps({'query': query, 'variables': variables}).encode())
        except (OSError, ValueError, subprocess.SubprocessError):
            continue
        if throttled_answer(output):
            if isinstance(report, dict):
                report['throttled'] = True
            break
        try:
            if output.returncode:
                continue
            response = json.loads(output.stdout)
            data = response['data']
            result = data['repository']
            if response.get('errors') or result['nameWithOwner'] != repo or data['rateLimit']['remaining'] < 1000:
                continue
            for i, (number, path, _) in enumerate(part):
                blob = result.get(f's{i}') or {}
                text, oid = blob.get('text'), blob.get('oid')
                if (blob.get('isBinary') is not False or blob.get('isTruncated') is not False
                        or not isinstance(text, str) or not isinstance(oid, str) or not OID.fullmatch(oid)):
                    continue
                data_bytes = text.encode('utf-8')
                if hashlib.sha1(b'blob %d\0' % len(data_bytes) + data_bytes).hexdigest() == oid:
                    found[number] = (path, oid, data_bytes)
        except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.SubprocessError):
            continue
    return found


def bounded(rows, inputs, used=None):
    # A delayed GitHub merge event leaves the credit queued. Keep the REST
    # fallback bounded even when the batch response is unavailable (used: the pass's count so far, kept across calls).
    used = [0] if used is None else used
    work = []
    for row in rows:
        number = str(row['pr']).encode('ascii')
        if number not in inputs:
            if used[0] >= REST_PER_PASS:
                continue
            used[0] += 1
        work.append((row, inputs.get(number)))
    return work


class Pass:
    """One bulk pass over the claimed rows (claim_credit_queue: in queue order, each with its place): prepare, send and
    acknowledge CHUNK rows at a time, within the deadline; then release the rows it did not start and defer the ones
    that failed (round 7), so the next pass, in this process or another, takes them in the store's order."""

    def __init__(self, root, rows, token, deadline):
        self.root, self.rows, self.token, self.deadline = root, rows, token, deadline
        self.inputs, self.sources = {}, {}
        self.read = 0            # rows of the claim read from GitHub (round 8: read_inputs)
        self.used = [0]          # REST fallbacks so far (bounded)
        self.throttled = False   # r7: a GraphQL read of this pass was throttled: no REST fallback
        self.memo = {}           # credit_batch's server switch, kept across chunks (and passes: MODE_FILE)
        self.carried = read_mode(root)
        if self.carried is not None:
            self.memo['disabled'] = self.carried
        self.reconnected = False
        self.settled = 0
        self.started = set()     # rows whose preparation started (round 7)
        self.failed = set()      # started, and not credited: no item, or the site's answer was not ok (and not unsent)
        self.acked = set()

    def statement(self, function, *args):
        """function(*args, token), reopening a lost psql session once in the pass (store() opens a new one on the next
        call)."""
        try:
            return function(*args, self.token)
        except RuntimeError:
            if self.reconnected:
                raise
            self.reconnected = True
            return function(*args, self.token)

    def acknowledge(self, ids):
        if not ids:
            return
        done = self.statement(acknowledge, ids)
        self.settled += len(done)
        self.acked |= done

    def reserve_point(self):
        """When preparation ends: the deadline less the least a send needs and its acknowledgement (ACK_SECONDS). The
        server's batch switch on: a batch call; off: a single; not known yet in this pass: a batch call the server may
        answer batch_disabled, then a single (round 3)."""
        if 'disabled' not in self.memo:
            send = credit_batch.BATCH_MIN_SECONDS + credit_batch.SINGLE_SECONDS
        elif self.memo['disabled']:
            send = credit_batch.SINGLE_SECONDS
        else:
            send = credit_batch.BATCH_MIN_SECONDS
        return self.deadline - send - ACK_SECONDS

    def read_inputs(self):
        """GraphQL inputs and merged files of the rows this pass can start, in queue order (round 8): READ_AHEAD rows
        first, then INPUT_CHUNK more at a time while fewer than READ_AHEAD of the rows read need a read (the others are
        started, so each further read buys progress), one group after the other. Each group's two reads (inputs, then
        merged files) take at most 2 x GRAPHQL_SECONDS; a group is not started unless it could end by the reserve
        point, and (round 9) a group after the first is not started unless a whole chunk (CHUNK_ESTIMATE, as run()
        asks before each chunk) still fits after its reads: at 973cbea a further group could start with time for its
        two reads and none for a chunk of the rows it read, so its queries bought nothing; and (round 10) unless
        PREP_MIN_SECONDS of preparation are left between its reads' worst-case end and the reserve point, which is
        earlier while the server's batch switch is unknown or off (round 9 asked for 1 s). self.read: how many rows of
        the claim were read (or, with no time for a first read, READ_AHEAD: they go to the bounded REST fallback). The
        rows after them are released unstarted. Before round 8 the whole claim was read every pass (400 rows: 4 + 4
        queries), though at most NO_SOURCE_PER_PASS of its slow rows could start."""
        self.read = 0
        while self.read < len(self.rows):
            read_end = time.monotonic() + 2 * GRAPHQL_SECONDS
            if read_end > self.reserve_point():
                break
            if self.read and (read_end + CHUNK_ESTIMATE > self.deadline
                              or read_end + PREP_MIN_SECONDS > self.reserve_point()):
                break   # rounds 9-10: no whole chunk, or too little preparation time, after this group's reads
            if sum(1 for row in self.rows[:self.read] if self.needs_read(row)) >= READ_AHEAD:
                break   # enough rows that need a read for every slot: reading more would only release them
            group = self.rows[self.read:self.read + (READ_AHEAD if self.read == 0 else INPUT_CHUNK)]
            # (r7: the group's reads end by read_end, the budget checked above, the seal chains' reads included:
            # before, each chain step was a fresh GRAPHQL_SECONDS call, and a 4-seal chain used 84 s of the 90)
            report = {}
            inputs = inputs_for(group, deadline=read_end, report=report)
            self.inputs.update(inputs)
            self.read += len(group)
            if report.get('throttled'):
                # (r7: GitHub throttled a read: the rows it did not answer are not "missing", and none of them goes
                # to credit.sh's REST reads this pass (up to REST_PER_PASS walks of 32 calls each, all throttled too);
                # nothing more is read, their merged files neither (credit.sh's one REST read of the merge commit
                # for a row with inputs is bounded as before); the rows read keep what was verified)
                self.throttled = True
                self.used[0] = REST_PER_PASS
                break
            self.sources.update(merged_sources(group, inputs, deadline=read_end, report=report))
            if report.get('throttled'):
                # (r8: the merged files' read throttled (HTTP 429 or 403 included): as a throttled inputs read, no
                # row goes to credit.sh's REST reads this pass, and nothing more is read)
                self.throttled = True
                self.used[0] = REST_PER_PASS
                break
        if self.read == 0:
            self.read = min(len(self.rows), READ_AHEAD)

    def needs_read(self, row):
        """Whether preparing the row may read GitHub (the slow path): no GraphQL inputs (credit.sh's REST reads), or one
        source file without its checked local copy (credit.sh's commit read, ledger_entry.py's raw read)."""
        number = str(row['pr']).encode('ascii')
        entry = self.inputs.get(number)
        if entry is None:
            return True
        files = entry[1]
        return (number not in self.sources and len(files) == 1
                and SOURCE_PATH.fullmatch(str(files[0].get('filename', ''))) is not None)

    def order(self):
        """The rows read (read_inputs) in the order they are prepared (round 5, round 8): first the OLDEST_SLOW oldest
        rows that need a read, then the rows that read nothing from GitHub, then the other rows that need a read, up to
        NO_SOURCE_PER_PASS of them in all; each class in the store's queue order (place). At most REST_PER_PASS of
        those slots go to rows without GraphQL inputs, counted while the slots are filled, so bounded() drops none of
        them and every slot is prepared. The rows left out are released at the end of the pass (release_credit): in
        their place, due again after RELEASE_COOLDOWN.

        Round 8: the oldest slow rows go first. Before, the fast rows always did: with enough of them to fill the pass,
        the slow rows were never reached, and the oldest of them was released in its place pass after pass."""
        read = self.rows[:self.read]
        if self.throttled:
            # (r7: GitHub throttled this pass's reads: only the rows that read nothing more from it are prepared)
            return [row for row in read if not self.needs_read(row)]
        picked, rest = [], REST_PER_PASS - self.used[0]
        for row in read:
            if len(picked) >= NO_SOURCE_PER_PASS:
                break
            if not self.needs_read(row):
                continue
            if str(row['pr']).encode('ascii') not in self.inputs:
                if rest <= 0:
                    continue
                rest -= 1
            picked.append(row)
        fast = [row for row in read if not self.needs_read(row)]
        return picked[:OLDEST_SLOW] + fast + picked[OLDEST_SLOW:]

    def alert_waiting(self):
        """Round 8: one ALERT line when a claimed row's place is PLACE_ALERT_SECONDS old (it has waited that long while
        due, behind other rows or released pass after pass), naming the oldest."""
        now = time.time()
        waiting = []
        for row in self.rows:
            try:
                age = now - stamp_seconds(row.get('place'))
            except (TypeError, ValueError, AttributeError):
                continue
            if age >= PLACE_ALERT_SECONDS:
                waiting.append((age, row))
        if waiting:
            age, row = max(waiting, key=lambda item: (item[0], -item[1]['id']))
            print(f"ALERT writer credit: {len(waiting)} claimed rows placed over {PLACE_ALERT_SECONDS // 3600} h ago; "
                  f"oldest {row['id']} (PR {row['pr']}) placed {row['place']} ({int(age // 60)} min)",
                  file=sys.stderr, flush=True)
        return len(waiting)

    def chunk(self, part):
        work = bounded(part, self.inputs, self.used)
        sources = [self.sources.get(str(row['pr']).encode('ascii')) for row, _ in work]
        cutoff = self.reserve_point()

        def start(i):
            # A row counts as started only once its preparation begins (round 7): one still queued behind 8 slow rows at
            # the reserve point is cancelled, never started, and released.
            if cutoff - time.monotonic() < 1:
                return None   # (prepare() itself would start nothing)
            self.started.add(work[i][0]['id'])
            return prepare(self.root, *work[i], deadline=cutoff, source=sources[i])
        pool = ThreadPoolExecutor(max_workers=8)
        try:
            # (in the pass's order: rows whose merged file was read in bulk, about a second each, first)
            futures = {i: pool.submit(start, i) for i in range(len(work))}
            # At the reserve point, what is ready goes; a row still preparing is stopped by its own timeout (the same
            # cutoff) and counts as failed; a row not started yet is cancelled and released.
            ready, _ = wait(futures.values(), timeout=max(0.0, cutoff - time.monotonic()))
        finally:
            pool.shutdown(wait=False, cancel_futures=True)
        items = [futures[i].result() if futures[i] in ready and futures[i].exception() is None else None
                 for i in range(len(work))]
        self.failed |= {row['id'] for (row, _), item in zip(work, items, strict=True)
                        if not item and row['id'] in self.started}
        entries = [{'id': str(row['id']), 'item': item} for (row, _), item in zip(work, items, strict=True) if item]
        confirmed = []
        # Only an indexed answer with state ok confirms its own item (credit_batch.state): a refusal, a missing index, a
        # transport or envelope error is a failed try (deferred, round 7), as a failed credit.sh call is; an item not
        # sent for lack of time (batch_unsent) is released. An item the server's batch switch made us send alone is
        # acknowledged as soon as it is confirmed.
        for answer in credit_batch.iter_submit(entries, send=credit_batch.post, single=credit_batch.post_single,
                                               memo=self.memo):
            if answer['state'] != 'ok':
                if answer['body'].get('error') != credit_batch.UNSENT[1]['error']:
                    self.failed.add(int(answer['id']))
                continue
            if answer.get('single'):
                self.acknowledge([int(answer['id'])])
            else:
                confirmed.append(int(answer['id']))
        self.acknowledge(confirmed)

    def run(self):
        longest = CHUNK_ESTIMATE
        credit_batch.DEADLINE = self.deadline
        try:
            self.alert_waiting()
            began = time.monotonic()
            if began + longest > self.deadline or began + 1 > self.reserve_point():
                return self.settled   # not enough time for a chunk: nothing is read, everything is released
            self.read_inputs()
            rows = self.order()
            for start in range(0, len(rows), CHUNK):
                began = time.monotonic()
                if began + longest > self.deadline or began + 1 > self.reserve_point():
                    break   # not enough time to finish another chunk: the rest is released
                self.chunk(rows[start:start + CHUNK])
                longest = max(longest, time.monotonic() - began)
        finally:
            credit_batch.DEADLINE = None
            # A switch "off" carried from an earlier pass was not asked again (no batch call was made): it is not
            # written again, so it ends after MODE_SECONDS and a later pass asks the server (it may be on by then).
            if 'disabled' in self.memo and not (self.carried and self.memo['disabled']):
                write_mode(self.root, self.memo['disabled'])
            self.requeue()
        return self.settled

    def requeue(self):
        """Round 7: hand the rows back to the store's queue. Failed rows are deferred (and a held one raises its ALERT);
        every other row not acknowledged (not started, or prepared and not sent) is released in its place. A row
        confirmed by the site whose acknowledgement found it no longer ours is not ours to release either. If the store
        cannot be reached, the rows stay claimed until their 5-minute lease ends, as before."""
        failed = self.failed - self.acked
        try:
            for item, (tries, first, after, held) in sorted(self.statement(defer, failed).items()):
                if held:
                    pr = next(row['pr'] for row in self.rows if row['id'] == item)
                    print(f'ALERT writer credit {item} (PR {pr}): not credited after {tries} tries since {first}; '
                          f'next try {after}; listed in {UNRESOLVED_FILE}', file=sys.stderr, flush=True)
            self.statement(release, [row for row in self.rows if row['id'] not in failed | self.acked])
        except (RuntimeError, ValueError, KeyError, TypeError, StopIteration):
            print('writer credit: the pass could not hand its rows back; they stay claimed until their lease ends',
                  file=sys.stderr, flush=True)


def write_whole(target, text):
    part = target.with_name(f'{target.name}.{os.getpid()}')
    try:
        part.write_text(text)
        os.replace(part, target)
    finally:
        if part.exists():
            part.unlink()


def read_mode(root):
    """The server's batch switch as a pass within MODE_SECONDS learned it: True (off: batch_disabled), False (on), or
    None (not known: no file, too old, from the future, unreadable)."""
    try:
        state, at = (root / MODE_FILE).read_text().split()
        age = time.time() - float(at)
    except (OSError, ValueError):
        return None
    if state not in ('on', 'off') or not -5 < age < MODE_SECONDS:   # (a few seconds of clock step allowed)
        return None
    return state == 'off'


def write_mode(root, disabled):
    """Keep what this pass learned of the server's switch for the next passes (read_mode); written whole (rename)."""
    target = root / MODE_FILE
    part = target.with_name(f'{MODE_FILE}.{os.getpid()}')
    try:
        part.write_text(f"{'off' if disabled else 'on'} {time.time():.3f}\n")
        os.replace(part, target)
    except OSError:
        try:
            part.unlink()
        except OSError:
            pass


def send(root, rows, token, deadline):
    """Prepare, send and acknowledge the claimed rows chunk by chunk until the deadline. The number settled."""
    return Pass(root, rows, token, deadline).run()


def process(root):
    if (root / 'budget_low').exists():
        return 0, 0
    token = str(uuid.uuid4())
    queue = queue_ready() if bulk_on() else None
    if queue != 'ready':
        if queue == 'denied':
            print('writer credit: OMA_CREDIT_BATCH=1 needs EXECUTE on migration 037\'s functions for this role; this '
                  'pass runs the per-row path', file=sys.stderr, flush=True)
        elif bulk_on():
            print('writer credit: OMA_CREDIT_BATCH=1 needs migration 037 (claim_credit_queue); this pass runs the '
                  'per-row path', file=sys.stderr, flush=True)
        rows = claim(token, SERIAL_CLAIM)
        if not rows:
            return 0, 0
        # (r8: the per-row path within an absolute deadline too, SEND_SECONDS from here: its GraphQL reads by
        # 2 x GRAPHQL_SECONDS, every credit.sh by the deadline; a throttled read sends no row to the REST fallback)
        deadline = time.monotonic() + SEND_SECONDS
        report = {}
        inputs = inputs_for(rows, deadline=min(deadline, time.monotonic() + 2 * GRAPHQL_SECONDS), report=report)
        if report.get('throttled'):
            # (r10, Codex/Neon: GitHub throttled the inputs' read: no row is settled this pass. r9 still settled the
            # rows it had inputs for, and each credit.sh then read its sources from GitHub (the merge commit by REST,
            # ledger_entry.py's raw read) while GitHub throttled. The rows stay claimed for a later pass.)
            print('writer credit: GitHub throttled the inputs read; this pass settles no row', file=sys.stderr, flush=True)
            return len(rows), 0
        work = bounded(rows, inputs)
        settled = 0
        with ThreadPoolExecutor(max_workers=8) as pool:
            results = pool.map(lambda item: settle(root, *item, deadline=deadline), work)
            for (row, _), success in zip(work, results, strict=True):
                if success and store(f"SELECT merger_handoff.acknowledge_credit({row['id']}, {literal(token)}::uuid);") == 't':
                    settled += 1
        return len(rows), settled
    deadline = time.monotonic() + SEND_SECONDS
    with persistent():
        rows = claim(token, claim_size(), queue=True)
        settled = send(root, rows, token, deadline) if rows else 0
        try:
            unresolved(root)   # (round 7: from the store, every pass, whoever claimed the rows)
        except (OSError, RuntimeError, ValueError, TypeError):
            pass
        return len(rows), settled


if __name__ == '__main__':
    try:
        claimed, settled = process(Path(sys.argv[1]).resolve())
        print(f'dedicated writer credits: {settled}/{claimed} acknowledged')
    except (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError):
        print('dedicated writer credit reconciliation deferred', file=sys.stderr)
        sys.exit(1)
