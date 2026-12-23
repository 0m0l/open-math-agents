"""Build and acknowledge a durable request from an accepted, re-linted verdict.

Migration 035 (supabase/pending-review/035_publisher.sql) adds the publication lanes. Commands:
  offer <work> <row> <pr> <head> <path> <mode> <lint> [<pending limit>] [--shadow] [--filing-at=<ISO time>]
  offer-lane <lane> <ref_key> <head> <filing_at> <request.json> [--shadow]
      prints acknowledged|merged|conflict|full|closed|retry (or shadow with --shadow). A [site] request (ref_key the
      claim, head the lane's key for the receipt set) is stored as one row per receipt file (035 offer_site, round 11)
  wait <lane> <ref_key> <head> <timeout_s>
      prints "merged <commit>" ([site], round 12: "merged <seq>=<commit>|<seq>=returned:<reason> ...", one token per
      receipt of the set, when one of them landed; '|' means either form, e.g. "merged 3=<40-hex> 4=returned:path-on-main"),
      "returned <reason>" or "timeout". The store is asked every 2 s on one connection held open; OMA_WAIT_POLL_SECONDS
      (1-60) asks every that many seconds instead, jittered up to half again (the site gate's workers: 10, so 10-15 s),
      and OMA_WAIT_ONE_SHOT=1 opens a connection for each ask and closes it (no connection held between asks)
  admission
      prints open while the sole publisher's admission is open (035 publisher.admit_until ahead of now: its heartbeat),
      else closed (the site gate's workers claim nothing without it)
  site-offered <claim>
      stdin: "<receipt seq> <path> <blob>" per line; prints the seq of each receipt the store holds in a [site] row not
      decided yet under ANOTHER claim (the same receipt number, path and blob, whatever the claim: 035 review, lane site,
      disposition null), one per line, then the line done (always: the answer is whole only with it). The site
      gate's workers neither check nor offer such a receipt again
  settle batch <ref_key> <head>
      the whole row at once (claim_credit_lane, acknowledge_credit); prints settled or none. The lanes use settle-items.
  settle-items <lane> <commit> <key> <path>... | settle-items <lane> -
      a batch or site lane has credited these landed files (by the row's key: the [batch] pull request, the [site]
      receipt number; the commit they landed in; their paths; with -, one "<commit> <key> <path>" per line on stdin):
      the store's credit of each row is acknowledged once every one of its files is settled (settle_lane_items, round
      12: all-or-nothing, never another row's file). Prints settled, partial or none (with -: "<commit> <key> <answer>"
      per (commit, key))
  finalize-items <lane> <commit> <key> <path>... | finalize-items <lane> -
      as settle-items, once the lane has also recorded these files' credit at the site (D1; round 8,
      finalize_lane_items, which the 035 rollback requires of every batch and site credit). Prints final, partial or none
  publisher-landings
      commits on stdin, one per line: which are the sole publisher's batch/site landings, from the store itself
      (035 publisher_landings). Prints "store 028" when the store has none of 035's tables, "store unknown" when it has
      them but does not name itself 035 revision 7 or later (schema_version) with publisher_landings(), else "store 035"
      then "<commit> confirmed|staged" for each landing (staged: pushed perhaps, confirm() not run yet). The lanes ask
      only about commits that carry the publisher's Published-by line; for those, anything but "store 035" is unknown
  restore <root> [--resume]
      rebuild the ordinary journal from the store at start-up; --resume on a restart in place (MERGER_RESUME), where a
      live review row that is a later queue form of the stored review is replaced instead of refused (restore_request)
  inspect, state, snapshot, preflight, verify-teardown as before.
"""
from contextlib import contextmanager, nullcontext
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import random
import re
import select
import ssl
import subprocess
import sys
import tempfile
import threading
import time
from urllib.parse import parse_qsl, unquote, urlsplit
import uuid

OID = re.compile(r'[0-9a-f]{40}')
PATH = re.compile(r"(proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean")
LANES = ('pr', 'batch', 'site')
REF_KEY = re.compile(r'[A-Za-z0-9][A-Za-z0-9_.:-]{0,127}')
# The land audit (tools/land_audit.py): a [site] file the checking server's accept lands, with no stock check, is named
# on its landing's "Land-audit: leanfast <path> <env commit>" line (tools/site_batch.sh message()), and its offer says
# which checker each file had (files[].checker: stock, or leanfast for the server's accept; site_rows keeps it as the
# row's landing.checker). A row without it (an offer from before the field) is not taken as stock: the publisher sends
# it back to be planned again (tools/writer_publish.py lane_problem, "checker-unknown").
LAND_AUDIT_LINE = re.compile(r'Land-audit: leanfast (\S+)(?: ([0-9a-f]{40}))?')
CHECKERS = ('stock', 'leanfast')
OFFER_STATES = ('acknowledged', 'full', 'conflict', 'merged', 'retry', 'closed')
STEP = re.compile(r'(.+\.R[0-9]+)\.H[0-9]+')


class Refusal(ValueError):
    """This module's own refusals. Their messages are fixed text (never store, Git, psql or input data), so the CLI
    prints them; any other error is still named by its type only."""


# `restore` exits with this on a Refusal (final: the store and the saved files really disagree, or a configuration or
# usage error no retry can fix: no store URL in a dedicated-store run, a malformed URL or CA file, a bad command), and 1
# on any other error (a store, network or file failure: tools/merger_loop.sh restore_durable_writer retries those).
REFUSED_EXIT = 3
# The conclusions of a queue row the merger never dispatches (tools/merger_pick.sh rank_merger_queue: no conclusion yet
# is watched, skipped and action_required are dropped; the run reads never list a cancelled run). A dispatcher's form
# of a stored review with one of these is not a form of the review the merger would run (round 4, see same_review).
UNDISPATCHED = frozenset({'', 'skipped', 'action_required', 'cancelled'})


def git(repo, *args):
    return subprocess.check_output(['git', '-C', repo, *args], text=True, timeout=8).rstrip('\n')


def api_evidence(work, repo, head, path):
    """The (head, path, blob) a review verified through GitHub's API when it has no head commit (git reads paused, or
    its head fetch failed): the checked file was read pinned to this head and its bytes hash to the blob id GitHub named
    there (tools/gh_get.sh gh_checked_file, tools/review_patch.py); tools/verdict_one.sh writes api-evidence. None while
    the head commit is here (its tree decides, as before) or there is no such evidence. The caller still requires the
    object and the linted file's bytes to be that blob."""
    try:
        text = (work / 'api-evidence').read_text(encoding='utf-8')
    except FileNotFoundError:
        return None
    # (never a lazy fetch of a missing head: that is the read this evidence replaces)
    if subprocess.run(['git', '-C', repo, 'cat-file', '-e', f'{head}^{{commit}}'], capture_output=True,
                      env=dict(os.environ, GIT_NO_LAZY_FETCH='1'), timeout=8).returncode == 0:
        return None
    fields = text.removesuffix('\n').split('\t')
    if len(fields) != 3 or fields[:2] != [head, path] or not OID.fullmatch(fields[2]) or '\n' in fields[2]:
        raise Refusal('the API evidence does not name the checked submission')
    return fields[2]


def intake_evidence(work, repo, head, path):
    """C1f: the blob the intake verified at (head, path), when the review did not fetch the head (tools/merger_intake.sh
    intake_head_evidence writes intake-evidence). None while the head commit is here (its tree decides, as before) or
    there is no such evidence. The caller still requires the object and the linted file's bytes to be that blob."""
    try:
        text = (work / 'intake-evidence').read_text(encoding='utf-8')
    except FileNotFoundError:
        return None
    # (never a lazy fetch of a missing head: that is the read this evidence replaces)
    if subprocess.run(['git', '-C', repo, 'cat-file', '-e', f'{head}^{{commit}}'], capture_output=True,
                      env=dict(os.environ, GIT_NO_LAZY_FETCH='1'), timeout=8).returncode == 0:
        return None
    fields = text.removesuffix('\n').split('\t')
    if len(fields) != 3 or fields[:2] != [head, path] or not OID.fullmatch(fields[2]) or '\n' in fields[2]:
        raise Refusal('the intake evidence does not name the checked submission')
    return fields[2]


def checked_request(work, row_file, pr, head, path, mode, lint_file):
    repo = work / 'base'
    row = row_file.read_text(encoding='utf-8').removesuffix('\n')
    fields = row.split('\t')
    if (len(fields) not in (7, 8) or row_file.name != f'{fields[0]}.{fields[2]}'
            or fields[1] != head or '\n' in row or '\r' in row
            or not re.fullmatch(r'[1-9][0-9]{0,8}', pr) or not OID.fullmatch(head)
            or not PATH.fullmatch(path) or mode not in ('new', 'replace')
            or mode == 'replace' and not path.startswith('proofs/')):
        raise Refusal('original review row does not match the checked submission')
    evidence = json.loads((work / 'artifact/verdict.json').read_text(encoding='utf-8'))
    lint = json.loads(lint_file.read_text(encoding='utf-8'))
    if (evidence.get('verdict') != 'accepted' or lint.get('ok') is not True
            or lint.get('file') != path or int((work / 'artifact/pr.txt').read_text(encoding='utf-8')) != int(pr)):
        raise Refusal('acceptance or trusted lint evidence is missing')
    checked_base = (work / 'writer-lint-base').read_text(encoding='utf-8').strip()
    lint_inputs = ('data', 'statements', 'reductions', 'content/proposals', 'content/physics/problems')
    if (not OID.fullmatch(checked_base)
            or git(repo, 'diff', '--cached', '--name-only', checked_base, '--', *lint_inputs)
            or git(repo, 'diff', '--name-only', '--', *lint_inputs, f':(exclude,literal){path}')
            or git(repo, 'ls-files', '--others', '--exclude-standard', '--', *lint_inputs,
                   f':(exclude,literal){path}')):
        raise Refusal('the lint inputs differ from the identified base')
    # The exact content lint read must also be the blob addressed by the reviewed head: read from the head when this
    # checkout has it, else (C1f, no per-review head fetch) the (head, path, blob) the intake verified, or the one the
    # review verified through GitHub's API (api_evidence).
    blob = intake_evidence(work, repo, head, path)
    if blob is None:
        blob = api_evidence(work, repo, head, path)
    if blob is None:
        blob = git(repo, 'rev-parse', '--verify', f'{head}:{path}')
    if (not OID.fullmatch(blob) or git(repo, 'cat-file', '-t', blob) != 'blob'
            or git(repo, 'hash-object', '--no-filters', '--', path) != blob):
        raise Refusal('the linted file differs from the head blob')
    # Lint can run from a warm checkout. Record the tools it actually used.
    tools = git(repo, 'rev-parse', '--verify', 'HEAD:tools')
    if git(repo, 'diff', '--name-only', 'HEAD', '--', 'tools') or not OID.fullmatch(tools):
        raise Refusal('the trusted lint tools changed in the review checkout')
    return dict(pr=int(pr), head=head, checked_base=checked_base, policy_tree=tools,
                blob=blob, path=path, mode=mode, queue_row=row)


def database_environment():
    # (PGCLIENTENCODING: the replies are decoded as UTF-8, whatever the server's or the locale's encoding)
    env = dict(os.environ, PGCONNECT_TIMEOUT='3', PGCLIENTENCODING='UTF8')
    url = env.pop('OMA_WRITER_PG_URL', '')
    ca_file = env.pop('OMA_WRITER_PG_CA_FILE', '')
    if not url:
        return env  # Local isolated test fixture.
    try:
        parts = urlsplit(url)
        parameters = parse_qsl(parts.query, strict_parsing=True, keep_blank_values=True)
        port = parts.port  # (a port that is not a number in range raises here)
    except ValueError:
        # (round 3: a URL that does not parse is a configuration error, as final as an invalid one; never its text)
        raise Refusal('invalid dedicated writer database URL') from None
    options = dict(parameters)
    if (parts.scheme not in ('postgresql', 'postgres') or not parts.hostname or not parts.username
            or not parts.password or not parts.path.startswith('/') or not parts.path[1:]
            or parts.fragment or len(parameters) != len(options) or set(options) - {'sslmode'}
            or options.get('sslmode', 'verify-full') not in ('require', 'verify-full')):
        raise Refusal('invalid dedicated writer database URL')
    # libpq accepts native connection fields through the child's environment.
    # Keep credentials out of argv and require a verified TLS endpoint.
    for key in list(env):
        if key.startswith('PG') and key not in ('PGCONNECT_TIMEOUT', 'PGCLIENTENCODING'):
            del env[key]
    database = unquote(parts.path[1:])
    if not re.fullmatch(r'[A-Za-z0-9_.-]+', database):
        raise Refusal('invalid dedicated writer database name')
    if ca_file and (not Path(ca_file).is_absolute() or not Path(ca_file).is_file()):
        raise Refusal('invalid dedicated writer CA file')
    env.update(PGHOST=parts.hostname, PGPORT=str(port or 5432), PGDATABASE=database,
               PGUSER=unquote(parts.username), PGPASSWORD=unquote(parts.password), PGSSLMODE='verify-full',
               PGSSLROOTCERT=ca_file or '/etc/ssl/certs/ca-certificates.crt')
    return env


def restore_configuration():
    """The start's restore checks what no retry can change before it reads the store (round 3: such a failure was
    retried for the whole window, as a store failure). A dedicated-store run (tools/merger_loop.sh exports
    OMA_DEDICATED_WRITER_STORE=1) without its store URL, a URL that does not parse or is not allowed, and a CA file that
    OpenSSL cannot load as trust anchors are Refusals (exit 3, final). An unreadable CA file (OSError) stays a transient
    error. Outside a dedicated-store run no URL is the local test fixture, as before.
    Round 4 (Codex): the CA file is parsed by OpenSSL itself (ssl.SSLContext.load_verify_locations, the call libpq's
    sslrootcert makes), not matched by a pattern: the pattern refused a valid certificate whose base64 lines end in
    spaces and passed a truncated DER or a SEQUENCE that is no X.509 certificate. The file is read first, so a read
    error (OSError: transient) is told apart from a parse error (ssl.SSLError: final). Only the error type is shown."""
    if os.environ.get('OMA_DEDICATED_WRITER_STORE') == '1' and not os.environ.get('OMA_WRITER_PG_URL'):
        raise Refusal('no dedicated writer database configured')
    database_environment()  # (its Refusals: the URL)
    ca_file = os.environ.get('OMA_WRITER_PG_CA_FILE', '')
    if os.environ.get('OMA_WRITER_PG_URL') and ca_file:
        Path(ca_file).read_bytes()  # (an OSError here, unreadable: transient, retried)
        try:
            ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT).load_verify_locations(cafile=ca_file)
        except ssl.SSLError:  # (before OSError, its base class: no certificate, or one OpenSSL cannot parse)
            raise Refusal('invalid dedicated writer CA file') from None


class Session:
    """One psql process for many statements. Each call ends with an echoed marker,
    so a lost reply, an SQL error (ON_ERROR_STOP ends psql) or a timeout all mean
    "not confirmed" and the session is discarded."""

    def __init__(self):
        self.process = subprocess.Popen(['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1'],
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        stderr=subprocess.DEVNULL, env=database_environment())
        self.used = time.monotonic()

    def run(self, query, timeout=8):
        marker = f'oma-{uuid.uuid4().hex}'
        deadline = time.monotonic() + timeout
        output = b''
        # The query is written without blocking, inside the same deadline as the answer: a blocking write of more
        # than the pipe holds (64 KB) to a psql that reads nothing (a dead or stalled connection) never returned.
        # The answer is read while the query is still being written (psql may answer before it has read it all).
        pending = memoryview(f'{query}\n\\echo {marker}\n'.encode('utf-8'))
        try:
            sink, stream = self.process.stdin.fileno(), self.process.stdout.fileno()
            os.set_blocking(sink, False)
            while not (output == f'{marker}\n'.encode() or output.endswith(f'\n{marker}\n'.encode())):
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise TimeoutError
                readable, writable, _ = select.select([stream], [sink] if pending else [], [], remaining)
                if not readable and not writable:
                    raise TimeoutError
                if writable:
                    try:
                        pending = pending[os.write(sink, pending):]
                    except BlockingIOError:
                        pass
                if readable:
                    chunk = os.read(stream, 65536)
                    if not chunk:
                        raise EOFError
                    output += chunk
            # Decoded inside the try: an answer that is not UTF-8 is "not confirmed" too, and the session is closed
            # (it used to escape as a UnicodeDecodeError with the session still open and reused).
            answer = output[:-len(marker) - 1].decode('utf-8').strip()
        except (OSError, EOFError, ValueError):   # UnicodeDecodeError is a ValueError
            self.close()
            raise RuntimeError('durable acknowledgement could not be confirmed') from None
        self.used = time.monotonic()
        return answer

    def close(self):
        if self.process.poll() is None:
            self.process.kill()
        self.process.wait()
        for stream in (self.process.stdin, self.process.stdout):
            try:
                stream.close()
            except OSError:
                pass


_session = None
_persistent = 0
_idle = None   # seconds: a persistent session idle longer than this is closed and reopened by the next store()
_session_lock = threading.Lock()  # The publisher's admission thread shares its session with the turn loop.


@contextmanager
def persistent(idle=None):
    """Reuse one connection for every store() call inside this block (the publisher,
    credit loop and wait). A single CLI offer keeps its one-shot psql call.
    idle (seconds, set by the outermost block): a session left unused longer than this (a long
    wait in between) is not reused: the next store() opens a new one."""
    global _persistent, _session, _idle
    if not _persistent:
        _idle = idle
    _persistent += 1
    try:
        yield
    finally:
        _persistent -= 1
        if not _persistent:
            _idle = None
            with _session_lock:   # never close a session another thread (the admission thread) is using
                if _session is not None:
                    _session.close()
                    _session = None


def release():
    """Close the persistent session now (before a long wait); the next store() inside the block opens a new one."""
    global _session
    with _session_lock:
        if _session is not None:
            _session.close()
            _session = None


def store(query, timeout=8):
    global _session
    if _persistent:
        if not query.rstrip().endswith(';'):
            raise Refusal('a stored query must end its statement')
        with _session_lock:
            if (_session is not None and _idle is not None and _session.process.poll() is None
                    and time.monotonic() - _session.used > _idle):
                _session.close()
                _session = None
            if _session is None or _session.process.poll() is not None:
                _session = Session()
            try:
                return _session.run(query, timeout)
            except RuntimeError:
                _session = None
                raise
    result = subprocess.run(['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1'],
                            input=query + '\n', env=database_environment(),
                            capture_output=True, text=True, encoding='utf-8', timeout=timeout)
    if result.returncode:
        raise RuntimeError('durable acknowledgement could not be confirmed')
    return result.stdout.strip()


def literal(value):
    # Keep validated text out of SQL syntax and connection details out of logs.
    return f"convert_from(decode('{value.encode('utf-8').hex()}', 'hex'), 'UTF8')"


def offer(request, limit=None, shadow=False):
    """Offer a decided review. limit (optional) can only tighten publisher_limits.pending.
    With shadow=True the row is stored with disposition 'shadow': never staged or credited."""
    if limit is not None and (type(limit) is not int or not 1 <= limit <= 1000000):
        raise Refusal('invalid pending limit')
    if request.get('lane') == 'site':
        return offer_site(request, shadow, limit)  # (round 11: one row per receipt file)
    wire = literal(json.dumps(request, separators=(',', ':')))
    # Without --shadow this is exactly 028's call, so the tools also run before 035 is applied.
    status = store('SET synchronous_commit = on;\n'
                   f"SELECT merger_handoff.offer({wire}::jsonb, {'NULL' if limit is None else limit}"
                   f"{', true' if shadow else ''});")
    if status not in OFFER_STATES + (('shadow',) if shadow else ()):
        raise RuntimeError('invalid durable acknowledgement')
    return status


def prerequisite_of(path):
    """The statement or reduction a submission is checked against (tools/batch_lib.sh prerequisite_of); None for one."""
    kind, _, name = path.partition('/')
    ident = name[:-len('.lean')]
    if kind == 'reductions':
        target = ident.rsplit('.R', 1)[0] if '.R' in ident else ident
        step = STEP.fullmatch(target)
        return f'reductions/{step[1]}.lean' if step else f'statements/{target}.lean'
    if kind == 'proofs':
        step = STEP.fullmatch(ident)
        return f'reductions/{step[1]}.lean' if step else f'statements/{ident}.lean'
    return None


def prerequisite_depth(path):
    depth, seen = 0, set()
    while (path := prerequisite_of(path)) and path not in seen:
        seen.add(path)
        depth += 1
    return depth


def site_rows(item):
    """Round 11: a [site] lane request (one claim's receipt set: ref_key the claim, head the lane's set key) as the store
    keeps it, ONE row per receipt file: ref_key <claim>:<receipt seq>, head the file's blob, filed at its receipt's time,
    its own Receipt: line and its author's Submitted-by: line(s) (the publisher aggregates a turn's rows into one [site]
    commit), and landing.unit, {path: blob} of the whole set (what the lane checked the file with: a prerequisite of the
    same claim lands with it or before it, tools/writer_publish.py). In filing order, prerequisites first among files
    filed in the same second (a new row's seq is its id: a statement then never ranks after its own proof)."""
    claim, landing, receipts = item['ref_key'], dict(item.get('landing') or {}), item.get('receipts')
    if not re.fullmatch(r'c[0-9]{1,64}', claim) or not landing or not isinstance(receipts, list):
        raise Refusal('a site request needs its claim, landing and receipts')
    lines = landing['message'].splitlines()
    unit = {f['path']: f['blob'] for f in item['files']}
    # (a "Land-audit:" line that is malformed, names a file the request does not land, or names one twice: refused, as
    # a file named on no line of its own would land with no audit)
    audit = [LAND_AUDIT_LINE.fullmatch(line) for line in lines if line.startswith('Land-audit: ')]
    named = [m[1] for m in audit if m]
    if not all(audit) or not set(named) <= set(unit) or len(named) != len(set(named)):
        raise Refusal('invalid Land-audit line in a site request')
    rows = []
    for file in item['files']:
        mine = [r for r in receipts if isinstance(r, dict) and r.get('path') == file['path']]
        if (len(mine) != 1 or type(mine[0].get('seq')) is not int or not 0 <= mine[0]['seq'] < 10**18
                or mine[0].get('blob', file['blob']) != file['blob']):
            raise Refusal('every file of a site request needs its one receipt')
        receipt = mine[0]
        own = [line for line in lines if line.startswith('Receipt: ') and line.split(' ')[2:3] == [file['path']]]
        if len(own) != 1:
            raise Refusal('every file of a site request needs its Receipt: line')
        author = own[0].split(' ')[3:4]
        submitted = receipt.get('submitted')
        if isinstance(submitted, str) and submitted.startswith('Submitted-by: ') and '\n' not in submitted:
            by = [submitted]
        else:
            by = [line for line in lines if line.startswith('Submitted-by: ') and line.split(' ')[1:2] == author]
        filed = file.get('filing_at', item['filing_at'])
        # (its "Land-audit: leanfast <path> <env>" line when the checking server's accept lands it: tools/land_audit.py
        # audits it, and the publisher holds it while main has the land audit's stop, tools/writer_publish.py)
        audited = [line for line in lines if line.startswith('Land-audit: ') and line.split(' ')[2:3] == [file['path']]]
        # (its checker, landing.checker: leanfast exactly when its line is there; none given: none kept, never stock)
        checker = file.get('checker')
        if checker is not None and (checker == 'leanfast') != bool(audited):
            raise Refusal('a site file\'s checker and its Land-audit line disagree')
        message = f'[site] 1 files (claim {claim})\n\n' + ''.join(f'{line}\n' for line in own + audited + by)
        kept = {key: value for key, value in file.items() if key != 'checker'}
        rows.append(dict(item, ref_key=f"{claim}:{receipt['seq']}", head=file['blob'], filing_at=filed,
                         files=[dict(kept, filing_at=filed)], receipts=[receipt],
                         landing=dict(landing, message=message, claim=claim, unit=unit,
                                      **({'checker': checker} if checker else {}))))
    rows.sort(key=lambda row: (filing_time(row['filing_at']), prerequisite_depth(row['files'][0]['path']),
                               row['files'][0]['path']))
    return rows


def offer_site(item, shadow=False, limit=None):
    """Round 11: a [site] lane request offered as its per-file rows, in one transaction (035 offer_site)."""
    rows = site_rows(item)
    wire = literal(json.dumps(rows, separators=(',', ':')))
    status = store('SET synchronous_commit = on;\n'
                   f"SELECT merger_handoff.offer_site({literal(item['ref_key'])}, {literal(item['head'])}, "
                   f"{wire}::jsonb, {'NULL' if limit is None else limit}, {'true' if shadow else 'false'});")
    if status not in OFFER_STATES + (('shadow',) if shadow else ()):
        raise RuntimeError('invalid durable acknowledgement')
    return status


BULK_SETS = 200  # [site] sets per offer_site_bulk transaction


def offer_site_bulk(items, shadow=False, limit=None):
    """C1d: many [site] lane requests (claim sets) offered in ONE transaction and one round trip: one 035 offer_site()
    call per set, in the given order, between BEGIN and COMMIT. Each set stays all-or-nothing on its own (offer_site's
    own block: a set answered closed or full takes none of its rows, and the sets after it are still offered); the
    answers come back in order, one per set. A lost reply, an SQL error or a timeout confirms nothing (the transaction
    is rolled back, or committed whole: an offer is idempotent, so the caller offers the same sets again)."""
    if limit is not None and (type(limit) is not int or not 1 <= limit <= 1000000):
        raise Refusal('invalid pending limit')
    if not items or len(items) > BULK_SETS or any(item.get('lane') != 'site' for item in items):
        raise Refusal(f'a bulk offer is 1 to {BULK_SETS} [site] sets')
    calls = []
    for item in items:
        wire = literal(json.dumps(site_rows(item), separators=(',', ':')))
        calls.append(f"SELECT merger_handoff.offer_site({literal(item['ref_key'])}, {literal(item['head'])}, "
                     f"{wire}::jsonb, {'NULL' if limit is None else limit}, {'true' if shadow else 'false'});")
    rows = sum(len(item['files']) for item in items)
    answers = store('SET synchronous_commit = on;\nBEGIN;\n' + '\n'.join(calls) + '\nCOMMIT;',
                    timeout=8 + rows // 100).splitlines()
    if len(answers) != len(items) or any(a not in OFFER_STATES + (('shadow',) if shadow else ()) for a in answers):
        raise RuntimeError('invalid durable acknowledgement')
    return answers


def filing_time(text):
    """An ISO 8601 time with a zone (2026-12-13T10:00:00Z), normalised to UTC."""
    if not isinstance(text, str) or not re.fullmatch(r'[0-9T:.+Z-]{10,40}', text):
        raise Refusal('invalid filing time')
    stamp = datetime.fromisoformat(text.replace('Z', '+00:00'))
    if stamp.tzinfo is None:
        raise Refusal('filing time needs a zone')
    return stamp.astimezone(timezone.utc).isoformat()


def lane_request(lane, ref_key, head, filing_at, request):
    """Validate a landing request of any lane (the 035 interface contract)."""
    if lane not in LANES or not REF_KEY.fullmatch(ref_key) or not OID.fullmatch(head):
        raise Refusal('invalid lane identity')
    if not isinstance(request, dict) or set(request) - {
            'files', 'receipts', 'parents', 'checked_base', 'policy_tree', 'queue_row'} - LANDING_FIELDS:
        raise Refusal('unknown landing request field')
    # A [site] row is one single-parent commit on main: no parents of its own. Others: the head (2-parent merge).
    files, parents = request.get('files'), request.get('parents', [] if lane == 'site' else [head])
    if (not isinstance(files, list) or not 1 <= len(files) <= 10000
            or not isinstance(parents, list) or not (0 if lane == 'site' else 1) <= len(parents) <= 64
            or not all(isinstance(p, str) and OID.fullmatch(p) for p in parents)
            or not isinstance(request.get('checked_base'), str) or not OID.fullmatch(request['checked_base'])):
        raise Refusal('invalid landing request')
    seen = set()
    for item in files:
        # filing_at (optional, [site] only): this file's own filing time (its receipt's). Round 11: a [site] request is
        # stored as one row per file (site_rows), and a [pr]/[batch] row has one filing time for all of its files (the
        # store refuses another), so every row has one rank on all of its paths.
        if (not isinstance(item, dict) or set(item) - {'filing_at', 'checker'} != {'path', 'blob', 'mode'}
                or 'filing_at' in item and lane != 'site'
                or 'checker' in item and (lane != 'site' or item['checker'] not in CHECKERS)
                or not isinstance(item['path'], str) or not PATH.fullmatch(item['path'])
                or not isinstance(item['blob'], str) or not OID.fullmatch(item['blob'])
                or item['mode'] not in ('new', 'replace')
                or item['mode'] == 'replace' and not item['path'].startswith('proofs/')
                or item['path'] in seen):
            raise Refusal('invalid landed file')
        seen.add(item['path'])
    files = [dict(item, filing_at=filing_time(item['filing_at'])) if 'filing_at' in item else item for item in files]
    receipts = request.get('receipts')
    if receipts is not None and not isinstance(receipts, (list, dict)):
        raise Refusal('invalid receipts')
    policy = request.get('policy_tree')
    if policy is not None and not (isinstance(policy, str) and OID.fullmatch(policy)):
        raise Refusal('invalid policy tree')
    item = dict(lane=lane, ref_key=ref_key, head=head, filing_at=filing_time(filing_at), files=files,
                receipts=receipts, parents=parents, checked_base=request['checked_base'], policy_tree=policy)
    landing = landing_fields(lane, ref_key, request)
    if landing:
        item['landing'] = landing
    if lane == 'pr':
        row = request.get('queue_row')
        if (not re.fullmatch(r'[1-9][0-9]{0,8}', ref_key) or len(files) != 1 or policy is None or 'filing_at' in files[0]
                or not isinstance(row, str) or '\n' in row or '\r' in row or not 1 <= len(row) <= 4096
                or row.split('\t')[1:2] != [head]):
            raise Refusal('a PR-lane request needs its PR number, one file, policy tree and queue row')
        item.update(pr=int(ref_key), queue_row=row, **files[0])
    elif 'queue_row' in request:
        raise Refusal('only the PR lane has a queue row')
    return item


LANDING_FIELDS = {'commit', 'message', 'objects_ref', 'author', 'claim', 'pr', 'rules'}
if os.environ.get('OMA_PUBLISHER_MIRROR') == '1':
    LANDING_FIELDS = LANDING_FIELDS | {'object_pack'}
# The proof admission rules a [site] lane checks its proofs under (tools/site_batch.sh proof_rules; landing.rules).
PROOF_RULES = ('tools/lint.py', 'tools/large_proofs.txt')


def proof_rules_valid(rules):
    """landing.rules: {rule file: its blob id when the lane checked, '' when absent there}, for every rule file."""
    return (isinstance(rules, dict) and set(rules) == set(PROOF_RULES)
            and all(isinstance(blob, str) and (blob == '' or OID.fullmatch(blob)) for blob in rules.values()))


def landing_fields(lane, ref_key, request):
    """What the publisher needs to land a batch or site row (stored in review.landing, not compared by offer):
    the lane's own commit and message (the publisher's commit carries the message verbatim, [batch]; or the Receipt:
    and Submitted-by: lines of it, [site]), and objects_ref, the ref the files' blobs are fetched from; [site] only:
    rules, the proof admission rules its plan() checked the files under (PROOF_RULES: blob ids), so the publisher sends a
    row back instead of landing it when main's rules changed since."""
    landing = {key: request[key] for key in LANDING_FIELDS if key in request}
    if not landing:
        return None
    if lane == 'pr':
        raise Refusal('the PR lane carries no landing fields')
    if 'object_pack' in landing and not re.fullmatch(r'[0-9a-f]{64}', str(landing['object_pack'])):
        raise Refusal('invalid object pack digest')
    message, commit, ref = landing.get('message'), landing.get('commit'), landing.get('objects_ref')
    if (not isinstance(message, str) or not 1 <= len(message.encode('utf-8')) <= 65536 or '\0' in message
            or commit is not None and not (isinstance(commit, str) and OID.fullmatch(commit))
            or not isinstance(ref, str)):
        raise Refusal('invalid landing message, commit or objects ref')
    if lane == 'batch':
        if (ref != f'refs/pull/{ref_key}/head' or not re.fullmatch(r'[1-9][0-9]{0,8}', ref_key)
                or landing.get('pr', int(ref_key)) != int(ref_key) or 'claim' in landing or 'rules' in landing
                or not isinstance(landing.get('author', 'x'), str)
                or not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9-]{0,38}(\[bot\])?', landing.get('author', 'x'))):
            raise Refusal('invalid batch landing')
    elif (not re.fullmatch(rf'refs/tags/oma-lane/site/{re.escape(ref_key)}/[0-9a-f]{{12}}', ref)
            or landing.get('claim', ref_key) != ref_key or 'pr' in landing or 'author' in landing
            or 'rules' in landing and not proof_rules_valid(landing['rules'])):
        raise Refusal('invalid site landing')
    return landing


# "returned <reason>", or "returned <reason> <path>" when the reason is about one file of the row (035 return_lane).
RETURNED = re.compile(r"returned [a-z][a-z0-9-]{0,39}(?: (?:proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean)?")
# A [site] set (round 12): one token per receipt of the set, "<seq>=<commit>" (its own row landed there) or
# "<seq>=returned:<reason>" (its row was returned); at least one landed.
SITE_TOKEN = r'[0-9]{1,18}=(?:[0-9a-f]{40}|returned:[a-z][a-z0-9-]{0,39})'
MERGED = re.compile(rf'merged {SITE_TOKEN}(?: {SITE_TOKEN}){{0,9999}}')
MERGED_ONE = re.compile(r'merged [0-9a-f]{40}')


def wait_poll():
    """(seconds between asks, one connection per ask): 2 s on one connection by default; OMA_WAIT_POLL_SECONDS and
    OMA_WAIT_ONE_SHOT (the site gate's many workers) ask less often, each on a connection of its own."""
    value = os.environ.get('OMA_WAIT_POLL_SECONDS', '')
    poll = float(int(value)) if re.fullmatch(r'[0-9]{1,2}', value) and 1 <= int(value) <= 60 else None
    return poll, os.environ.get('OMA_WAIT_ONE_SHOT') == '1'


def wait(lane, ref_key, head, timeout):
    """Poll the decision until it is published or returned: on one persistent connection every 2 s, or (wait_poll)
    every OMA_WAIT_POLL_SECONDS, jittered, on a short-lived connection each time. A timeout leaves the rows pending."""
    if lane not in LANES or not REF_KEY.fullmatch(ref_key) or not OID.fullmatch(head) or not 0 <= timeout <= 3600:
        raise Refusal('invalid wait')
    deadline = time.monotonic() + timeout
    query = f'SELECT merger_handoff.outcome({literal(lane)}, {literal(ref_key)}, {literal(head)});'
    poll, one_shot = wait_poll()
    with nullcontext() if one_shot else persistent():
        while True:
            try:
                answer = store(query)
            except (RuntimeError, subprocess.SubprocessError, OSError):
                answer = ''  # Reconnect on the next poll (a one-shot ask that timed out too).
            if (MERGED if lane == 'site' else MERGED_ONE).fullmatch(answer) or RETURNED.fullmatch(answer):
                return answer
            if answer not in ('', 'pending'):
                raise RuntimeError('invalid durable outcome')
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return 'timeout'
            time.sleep(min(2.0 if poll is None else poll * (1 + random.random() / 2), remaining))


def admission():
    """open while the sole publisher's admission window (035 publisher.admit_until, kept ahead by its heartbeat) is
    ahead of now; closed otherwise (no publisher row, admission closed or lapsed)."""
    answer = store('SELECT coalesce((SELECT admit_until > statement_timestamp() FROM merger_handoff.publisher '
                   'WHERE singleton), false);')
    if answer not in ('t', 'f'):
        raise RuntimeError('invalid admission answer')
    return 'open' if answer == 't' else 'closed'


def site_offered(claim, receipts):
    """The receipts (seq, path, blob) offered in a [site] row that is not decided yet under another claim than this one:
    by the receipt itself, never the claim (the site gate's workers, each with an outbox of its own, re-claim a receipt
    another worker offered once that worker's wait ran out)."""
    if not re.fullmatch(r'c[0-9]{1,64}', claim) or not 1 <= len(receipts) <= 10000 or not all(
            re.fullmatch(r'[0-9]{1,18}', seq) and PATH.fullmatch(path) and OID.fullmatch(blob)
            for seq, path, blob in receipts):
        raise Refusal('invalid site-offered request')
    wire = literal(json.dumps([{'seq': int(seq), 'path': path, 'blob': blob} for seq, path, blob in receipts],
                              separators=(',', ':')))
    # (the GIN index review_site_receipts on receipts: one containment probe per receipt)
    answer = store("SELECT coalesce(string_agg(DISTINCT (q ->> 'seq'), ' '), '') "
                   f'FROM jsonb_array_elements({wire}::jsonb) q WHERE EXISTS (SELECT FROM merger_handoff.review r '
                   "WHERE r.lane = 'site' AND r.disposition IS NULL AND r.receipts @> jsonb_build_array(q) "
                   f"AND split_part(r.ref_key, ':', 1) <> {literal(claim)});")
    if not re.fullmatch(r'([0-9]{1,18}( [0-9]{1,18})*)?', answer):
        raise RuntimeError('invalid site-offered answer')
    return answer.split()


def settle(lane, ref_key, head):
    """A batch or site lane has credited and reported its landed row: settle the store's credit for that one row."""
    # (round 11: a [site] row is one receipt file now, and the lane settles by file: settle-items)
    if lane != 'batch' or not REF_KEY.fullmatch(ref_key) or not OID.fullmatch(head):
        raise Refusal('invalid settle')
    token = uuid.uuid4()
    answer = store('SET synchronous_commit = on;\n'
                   f"SELECT count(*) FROM merger_handoff.claim_credit_lane({literal(lane)}, '{token}'::uuid, 1, "
                   f"{literal(ref_key)}, {literal(head)}) c WHERE merger_handoff.acknowledge_credit(c.id, '{token}'::uuid);")
    if answer not in ('0', '1'):
        raise RuntimeError('invalid durable credit answer')
    return 'settled' if answer == '1' else 'none'


# The row a lane settles (round 12): a [batch] row's pull request, a [site] row's receipt number.
LANE_KEY = {'batch': re.compile(r'[1-9][0-9]{0,17}'), 'site': re.compile(r'[0-9]{1,18}')}


def settle_items(lane, commit, key, paths, final=False):
    """The lane credited these files of its row `key` landed in `commit`: settle exactly those (settle_lane_items).
    final: the lane has recorded their credit at the site (D1) too (round 8, finalize_lane_items: the rollback requires
    it). Round 12: by the row's key too, all-or-nothing (none unless every path is a file of that row there)."""
    if (lane not in ('batch', 'site') or not OID.fullmatch(commit) or not isinstance(key, str)
            or not LANE_KEY[lane].fullmatch(key) or not 1 <= len(paths) <= 10000
            or not all(isinstance(path, str) and PATH.fullmatch(path) for path in paths)):
        raise Refusal('invalid settle')
    items = ','.join(literal(path) for path in sorted(set(paths)))
    function = 'finalize_lane_items' if final else 'settle_lane_items'
    answer = store('SET synchronous_commit = on;\n'
                   f"SELECT merger_handoff.{function}({literal(lane)}, {literal(key)}, {literal(commit)}, "
                   f"ARRAY[{items}]::text[]);")
    if answer not in (('final', 'partial', 'none') if final else ('settled', 'partial', 'none')):
        raise RuntimeError('invalid durable credit answer')
    return answer


# The schema revision of 035 whose publisher_landings() the lanes trust (035_publisher.sql: schema_version ('035', 7)).
PUBLISHER_LANDINGS_REVISION = 7


def publisher_landings(commits):
    """(version, {commit: state}): version '035' and the commits the store says are batch/site landings; '028' when the
    store has none of 035's tables (nothing else is asked then); 'unknown' when 035's tables are there but the store
    does not name itself 035 revision >= 7 with publisher_landings() (an earlier 035: its answers are not trusted).
    Round 7: the schema is named explicitly (schema_version), never inferred from the function alone."""
    commits = sorted(set(commits))
    if len(commits) > 100000 or not all(isinstance(c, str) and OID.fullmatch(c) for c in commits):
        raise Refusal('invalid commits')
    with persistent():
        has = store("SELECT (to_regclass('merger_handoff.review_file') IS NOT NULL)::text || ' ' || "
                    "(to_regclass('merger_handoff.schema_version') IS NOT NULL)::text || ' ' || "
                    "(to_regprocedure('merger_handoff.publisher_landings(text[])') IS NOT NULL)::text;")
        if not re.fullmatch(r'(true|false) (true|false) (true|false)', has):
            raise RuntimeError('invalid durable answer')
        tables, versioned, function = (part == 'true' for part in has.split())
        if not tables:
            return '028', {}
        if not versioned or not function:
            return 'unknown', {}
        revision = store("SELECT coalesce(max(revision), 0) FROM merger_handoff.schema_version WHERE migration = '035';")
        if not re.fullmatch(r'[0-9]{1,9}', revision):
            raise RuntimeError('invalid durable answer')
        if int(revision) < PUBLISHER_LANDINGS_REVISION:
            return 'unknown', {}
        found = {}
        for start in range(0, len(commits), 5000):
            chunk = commits[start:start + 5000]
            answer = store("SELECT landing || ' ' || state FROM merger_handoff.publisher_landings(ARRAY["
                           + ','.join(f"'{c}'" for c in chunk) + "]::text[]);")
            for line in answer.splitlines():
                commit, _, state = line.partition(' ')
                if commit not in chunk or state not in ('confirmed', 'staged'):
                    raise RuntimeError('invalid durable answer')
                # (confirmed wins: a commit is staged only until confirm() ran)
                if found.get(commit) != 'confirmed':
                    found[commit] = state
    return '035', found


def review_state(pr, head, path=None):
    if type(pr) is not int or not 0 < pr < 2**31 or not OID.fullmatch(head):
        raise Refusal('invalid review identity')
    if path is not None and not PATH.fullmatch(path):
        raise Refusal('invalid review path')
    status = store(f'SELECT merger_handoff.review_state({pr}, {literal(head)}, '
                   f'{literal(path) if path is not None else "NULL"});')
    if status not in ('pending', 'merged', 'blocked', 'ordinary'):
        raise RuntimeError('invalid durable review state')
    return status


def saved_requests(source='waiting', lanes=None):
    """The view's PR reviews. Its [batch]/[site] rows (035), read by the same query, are appended to lanes when given:
    the ordinary writer gives them back from this snapshot without a query of its own (a 028-only store has none)."""
    if source not in ('waiting', 'replay', 'completed'):
        raise Refusal('unknown durable view')
    output = store(f'SELECT row_to_json(r) FROM merger_handoff.{source}() r;')
    # Batch and site rows are the publisher's (035); the ordinary journal holds PR reviews only.
    every = list(map(json.loads, output.splitlines()))
    reviews = [row for row in every if row.get('lane', 'pr') == 'pr']
    if lanes is not None:
        lanes.extend(row for row in every if row.get('lane', 'pr') != 'pr')
    for row in reviews:
        fields = row['queue_row'].split('\t')
        if (len(fields) not in (7, 8) or not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]*', fields[0])
                or type(row['pr']) is not int or not 0 < row['pr'] < 10**9
                or '\n' in row['queue_row'] or '\r' in row['queue_row']
                or not re.fullmatch(r'[1-9][0-9]*', fields[2]) or fields[1] != row['head']
                or not OID.fullmatch(row['head'])
                or (not OID.fullmatch(row['merge']) if source == 'completed' else not PATH.fullmatch(row['path']))):
            raise Refusal('invalid original row in the durable review store')
    return reviews


def waiting(lanes=None):
    return saved_requests(lanes=lanes)


def write(destination, content):
    with tempfile.NamedTemporaryFile(dir=destination.parent, prefix='.' + destination.name + '.',
                                     mode='w', encoding='utf-8', delete=False) as out:
        out.write(content)
    Path(out.name).replace(destination)


def run_key(row):
    run, _, attempt, *_ = row['queue_row'].split('\t')
    return f'{run}.{attempt}'


def same_review(text, queue_row, dispatched=False):
    """Whether a saved review-rows/<run>.<attempt> file is another queue row of the very review the store holds: one
    line of 7 or 8 tab fields with the store row's run id, head and attempt. The live dispatcher rewrites that file each
    time it admits the run again (tools/merger_order.sh save_merger_turn) with the queue's current text for it, whose
    other fields can differ from the text stored at the offer: a [batch] row re-emitted by tools/batch_verdicts.sh from
    a newer cumulative artifact (url, updated, conclusion), a check-proof row read again from the API (updated), the
    queue ranking's 8th (mode) field (tools/merger_pick.sh).
    dispatched (round 4, Codex and Neon): the form is taken as it is, in place of the stored text (the publisher's live
    return_to_review keeps it, verify_teardown takes it as the review's claim), so it must also be a form the merger
    would dispatch as this review: the same lane (a [batch] row, mode "batch", on both sides or on neither) and a
    conclusion the merger dispatches (not UNDISPATCHED). A restart in place (resume) replaces the file by the stored
    row, so it does not ask this."""
    line = text.removesuffix('\n')
    fields, stored = line.split('\t'), queue_row.split('\t')
    if not (text.endswith('\n') and '\n' not in line and '\r' not in line and len(fields) in (7, 8)
            and (fields[0], fields[1], fields[2]) == (stored[0], stored[1], stored[2])):
        return False
    if dispatched:
        batch = lambda row: len(row) == 8 and row[7] == 'batch'
        return batch(fields) == batch(stored) and fields[5] not in UNDISPATCHED
    return True


def restore_request(root, row, resume=False, live=False):
    """Write a stored review back to the ordinary journal (review-rows/<key> and its file turn). A cold start finds no
    live row file. A restart in place (resume: MERGER_RESUME, the same runner after an exec) finds the files the
    previous version left, so a file there that is another form of the same review (same_review) is the dispatcher's
    later text, not a conflict: it is replaced by the stored row, so the warm journal is the one a cold start would
    rebuild. Any other difference is still refused.
    live: the publisher's return_to_review, while the merger runs. The dispatcher can rewrite this very file at any
    moment (tools/merger_order.sh save_merger_turn: no lock the publisher takes), so a same-review file is accepted as
    it is and only logged: replacing it could undo a newer admission's write, and the store row, which stays, is the
    authority (a later start restores from it). Any other difference is still refused, and so (round 4) is a same-review
    file the merger would not dispatch as this review: another lane, or a conclusion it never dispatches."""
    key = run_key(row)
    turn = root / 'writer-turns' / key
    original = root / 'review-rows' / key
    if original.exists():
        text = original.read_text(encoding='utf-8')
        if text != row['queue_row'] + '\n':
            if not (live and same_review(text, row['queue_row'], dispatched=True)
                    or resume and not live and same_review(text, row['queue_row'])):
                raise Refusal('durable request and saved queue row disagree')
            if live:
                print(f'writer admission: review row {key} kept: the dispatcher holds a later queue form of it',
                      file=sys.stderr)
            else:
                print(f'writer admission: review row {key} restored from the store over a later queue form of it',
                      file=sys.stderr)
                write(original, row['queue_row'] + '\n')
    else:
        write(original, row['queue_row'] + '\n')
    turn.parent.mkdir(exist_ok=True)
    write(turn, f"{row['pr']}\t{row['path']}\n")


def restore_completed(root):
    for row in saved_requests('completed'):
        key = run_key(row)
        exact = root / 'done' / f"pr.{row['pr']}.{row['head']}"
        # Record the decision before retiring recovery inputs. The DB remains
        # the authority if the runner dies before saving its next checkpoint.
        if not exact.exists():
            now = int(time.time())
            with (root / 'writer-decisions.log').open('a', encoding='utf-8') as log:
                log.write(f"{now} {row['pr']} {row['head']} {row['merge']}\n")
            exact.touch()
            with (root / 'verdicts.log').open('a', encoding='utf-8') as log:
                log.write(f"{now} {row['pr']}\n")
        (root / 'done' / key).touch()
        (root / 'review-rows' / key).unlink(missing_ok=True)
        (root / 'writer-turns' / key).unlink(missing_ok=True)


def snapshot(root, restore=False, resume=False):
    """Publish dispatch hints. A start (cold, or in place with resume) also reconstructs the saved inputs."""
    if restore:
        restore_completed(root)
        for row in saved_requests('replay'):
            key = run_key(row)
            if (row['disposition'] == 'retry' and
                    (root / 'done' / f"pr.{row['pr']}.{row['head']}").exists()):
                (root / 'writer-turns' / key).unlink(missing_ok=True)
                continue
            restore_request(root, row, resume)

    hints = []
    for row in waiting():
        hints.append(f"{row['pr']}.{row['head']}\t{run_key(row)}\n")
    write(root / 'writer-pending.tsv', ''.join(hints))


def verify_teardown(checkpoint):
    """Check a saved merger checkpoint after admission and publication have stopped."""
    ready = store("""
        SELECT (admit_until IS NULL OR admit_until <= statement_timestamp())
            AND merger_handoff.cooled_down()
            AND NOT EXISTS (SELECT FROM merger_handoff.waiting())
            AND NOT EXISTS (SELECT FROM merger_handoff.credit WHERE acknowledged_at IS NULL)
        FROM merger_handoff.publisher WHERE singleton;
    """)
    if ready != 't':
        return 'admission, publication, pending reviews, or credits have not settled'
    done = set((checkpoint / 'done.list').read_text(encoding='utf-8').splitlines())
    queue = set((checkpoint / 'queue.tsv').read_text(encoding='utf-8').splitlines())
    turns = set((checkpoint / 'writer-turns.tsv').read_text(encoding='utf-8').splitlines())
    for row in saved_requests('completed'):
        if f"pr.{row['pr']}.{row['head']}" not in done:
            return f"checkpoint is missing the publication receipt for PR #{row['pr']}"
    for row in saved_requests('replay'):
        if f"pr.{row['pr']}.{row['head']}" in done:
            continue
        key = run_key(row)
        # (round 3: the checkpoint's queue can hold the dispatcher's later form of the stored row, the same review
        # (same_review: run id, head and attempt); restore_request keeps that form live, so it is the review's claim)
        # (round 4: and one the merger would dispatch as this review: same lane, a dispatched conclusion)
        queued = row['queue_row'] in queue or any(same_review(line + '\n', row['queue_row'], dispatched=True)
                                                  for line in queue)
        if key in done or not queued or f"{key}\t{row['pr']}\t{row['path']}" not in turns:
            return f"checkpoint is missing the retry or filing-order claim for PR #{row['pr']}"
    return None


def main(args):
    action, *arguments = args
    if action == 'preflight' and not arguments:
        if not os.environ.get('OMA_WRITER_PG_URL') or store('SELECT merger_handoff.cooled_down() IS NOT NULL;') != 't':
            sys.exit('dedicated writer database preflight failed')
        print('Dedicated writer database: verified TLS and migration 028 available')
        return
    if action == 'verify-teardown':
        checkpoint, = arguments
        if issue := verify_teardown(Path(checkpoint)):
            sys.exit(f'Dedicated writer teardown blocked: {issue}')
        print('Dedicated writer teardown checks passed')
        return
    if action == 'state':
        pr, head, *path = arguments
        print(review_state(int(pr), head, *path))
        return
    if action in ('snapshot', 'restore'):
        if not arguments:
            raise Refusal('invalid admission command')
        root, *flags = arguments
        if flags not in ([], ['--resume']) or flags and action != 'restore':
            raise Refusal('invalid admission command')
        if action == 'restore':
            restore_configuration()
        snapshot(Path(root), restore=action == 'restore', resume=bool(flags))
        return
    if action == 'offer-lane':
        shadow = arguments[-1:] == ['--shadow']
        lane, ref_key, head, filing_at, request_file = arguments[:-1] if shadow else arguments
        request = json.loads(Path(request_file).read_text(encoding='utf-8'))
        item = lane_request(lane, ref_key, head, filing_at, request)
        print(offer(item, shadow=shadow))
        return
    if action == 'offer-site-bulk':
        # stdin: one "<claim>\t<set key>\t<filing_at>\t<request file>" per [site] set; out: "<claim> <answer>" each.
        shadow = arguments == ['--shadow']
        if arguments and not shadow:
            raise Refusal('invalid admission command')
        items = []
        for line in sys.stdin.read().splitlines():
            if line.strip():
                claim, key, filing_at, request_file = line.split('\t')
                request = json.loads(Path(request_file).read_text(encoding='utf-8'))
                items.append(lane_request('site', claim, key, filing_at, request))
        for item, answer in zip(items, offer_site_bulk(items, shadow=shadow), strict=True):
            print(item['ref_key'], answer)
        return
    if action == 'settle':
        lane, ref_key, head = arguments
        print(settle(lane, ref_key, head))
        return
    if action in ('settle-items', 'finalize-items'):
        final = action == 'finalize-items'
        lane, commit, *rest = arguments
        if commit == '-' and not rest:
            landed = {}
            for line in sys.stdin.read().splitlines():
                if line.strip():
                    merge, key, path = line.split()
                    landed.setdefault((merge, key), []).append(path)
            with persistent():
                for (merge, key), items in landed.items():
                    print(merge, key, settle_items(lane, merge, key, items, final))
            return
        key, *paths = rest
        print(settle_items(lane, commit, key, paths, final))
        return
    if action == 'publisher-landings' and not arguments:
        version, found = publisher_landings([line.strip() for line in sys.stdin.read().splitlines() if line.strip()])
        print(f'store {version}')
        for commit in sorted(found):
            print(commit, found[commit])
        return
    if action == 'site-offered':
        claim, = arguments
        receipts = [tuple(line.split()) for line in sys.stdin.read().splitlines() if line.strip()]
        if not all(len(r) == 3 for r in receipts):
            raise Refusal('invalid site-offered request')
        for seq in site_offered(claim, receipts):
            print(seq)
        # (review round 6: the answer ends with this line, also when nothing is pending, so that the caller can tell
        # "nothing pending" from an answer lost or cut short)
        print('done')
        return
    if action == 'admission' and not arguments:
        print(admission())
        return
    if action == 'wait':
        lane, ref_key, head, timeout = arguments
        if not re.fullmatch(r'[0-9]{1,4}', timeout):
            raise Refusal('invalid wait timeout')
        print(wait(lane, ref_key, head, int(timeout)))
        return
    work, original, pr, head, path, mode, lint, *options = arguments
    shadow = '--shadow' in options
    filed = [o for o in options if o.startswith('--filing-at=')]
    limits = [o for o in options if not o.startswith('--')]
    if action != 'offer' and (shadow or filed):
        raise Refusal('invalid admission command')
    if (options.count('--shadow') > 1 or len(filed) > 1 or len(limits) > 1
            or len(options) != int(shadow) + len(filed) + len(limits)
            or limits and not re.fullmatch(r'[1-9][0-9]{0,6}', limits[0])):
        raise Refusal('invalid admission command')
    request = checked_request(Path(work), Path(original), pr, head, path, mode, Path(lint))
    if filed:
        request['filing_at'] = filing_time(filed[0].removeprefix('--filing-at='))
    if action == 'inspect' and not options:
        print(json.dumps(request, separators=(',', ':')))
    elif action == 'offer' and (limits or shadow):
        print(offer(request, int(limits[0]) if limits else None, shadow=shadow))
    else:
        raise Refusal('invalid admission command')


if __name__ == '__main__':
    try:
        main(sys.argv[1:])
    except (OSError, ValueError, AttributeError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError) as error:
        # Database and Git diagnostics can include connection or input details: only this module's own refusals (fixed
        # text) are printed.
        if isinstance(error, Refusal):
            print(f'writer admission deferred (ValueError): {error}', file=sys.stderr)
        else:
            print(f'writer admission deferred ({type(error).__name__})', file=sys.stderr)
        sys.exit(REFUSED_EXIT if isinstance(error, Refusal) and sys.argv[1:2] == ['restore'] else 1)
