"""Prepare and publish checked requests without retaining review checkouts."""
import base64
from concurrent.futures import CancelledError, ProcessPoolExecutor, ThreadPoolExecutor, TimeoutError as FutureTimeout
from concurrent.futures.process import BrokenProcessPool
from contextlib import contextmanager, nullcontext
from dataclasses import dataclass, field
from datetime import datetime, timezone
import fcntl
from functools import lru_cache
import json
import locale
import math
import multiprocessing
import os
from pathlib import Path
import random
import re
import shutil
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
import threading
import time
import uuid

sys.path.insert(0, str(Path(__file__).resolve().parent))
import group_receipt
from merger_turn import first_writer_blocker, writer_blockers, writer_turn_clear
import publication_guard
import writer_paths
import writer_mirror
import writer_finalize
import writer_admission
from writer_admission import OID, PATH, literal, restore_completed, restore_request, store, waiting, write

MAIN = 'refs/heads/main'
OWNER = 'refs/heads/merger-writer-owner'
JOURNAL = group_receipt.REF
REFS = (MAIN, JOURNAL, OWNER)
# The admission limit's maximum, including same-file siblings. C1e: 512 -> 1536, the sole publisher's widest frontier
# (stage_members 1,500, migration 036) plus margin. With Phase B off the dedicated writer's store holds at most 028's 512
# pending rows, so rows[:SCAN_LIMIT] is the same list as before.
SCAN_LIMIT = 1536
SWITCH_SECONDS = 150
MAIN_LOCK = Path('/tmp/oma-git-merge-main.lock')  # One push to main at a time on this runner (git_merge.sh's lock 8).
HANDOFF_SECONDS = 330  # Floor; a large staged pack gets its byte-scaled push kill + 30 s.
HANDOFF_DEADLINE = 'publisher-handoff-until'


def mirror_barrier(root, *, pushing=False, kill=0):
    """A persistent handoff deadline, fixed before staging; recovery never renews it."""
    deadline = root / HANDOFF_DEADLINE
    if pushing or not deadline.exists():
        write(deadline, f'{int(time.time()) + max(HANDOFF_SECONDS, kill + 30)}\n')
    return int(deadline.read_text().strip())


def scan_limit():
    return 8192 if writer_mirror.enabled() else SCAN_LIMIT


@dataclass(frozen=True)
class Revision:
    pr: int
    head: str


_PREPARE_GIT = threading.local()


def _prepare_git_options():
    # Only Git in the serial preparation thread inherits its slot claim. A
    # concurrent heartbeat/psql child must never keep this flock alive.
    claim = getattr(_PREPARE_GIT, 'claim', None)
    return {'pass_fds': (claim.fileno(),)} if claim is not None else {}


def git(repo, *args, data=None, timeout=25):
    """git's stdout (stripped). Its stderr is captured (and still written to ours), so a failure carries it
    (CalledProcessError.stderr): fetch_error() reads an ls-remote's HTTP 429 as 'rate', not 'error'."""
    encoding = locale.getpreferredencoding(False)
    result = subprocess.run(['git', '-C', str(repo), *args], capture_output=True, timeout=timeout,
                            input=data.encode(encoding) if isinstance(data, str) else data, **_prepare_git_options())
    stderr = result.stderr.decode(encoding, 'replace')
    if stderr and not writer_mirror.enabled():
        sys.stderr.write(stderr)
    if args and args[0] in ('fetch', 'ls-remote'):
        writer_mirror.check_rate(result)
    if result.returncode:
        raise subprocess.CalledProcessError(result.returncode, result.args, result.stdout.decode(encoding, 'replace'),
                                            stderr)
    # (as check_output(text=True) read it: strict decoding, universal newlines)
    return result.stdout.decode(encoding).replace('\r\n', '\n').replace('\r', '\n').strip()


def remote_tips(repo, *, require_owner=True):
    tips = dict.fromkeys(REFS)
    raw = (writer_mirror.publication_refs(repo) if writer_mirror.enabled() else
           git(repo, 'ls-remote', '--refs', '--heads', 'origin', *REFS))
    for line in raw.splitlines():
        oid, ref = line.split('\t')
        if ref not in tips or tips[ref] is not None or not OID.fullmatch(oid):
            raise ValueError('invalid remote publication refs')
        tips[ref] = oid
    if not tips[MAIN] or (require_owner and not tips[OWNER]):
        raise ValueError('main or publisher ownership ref is missing')
    if writer_mirror.enabled():
        writer_finalize.record_push(repo, tips[MAIN])
    return tips


def owner_commit(repo, previous):
    tree = git(repo, 'mktree', data='')
    parents = ['-p', previous] if previous else []
    return git(repo, *group_receipt.IDENTITY, 'commit-tree', tree, *parents,
               '-m', f'Merger writer {uuid.uuid4()}')


def library_module(path):
    # check.sh stages each flat filename under its library and replaces punctuation with underscores.
    match = re.fullmatch(rb"(statements|reductions)/([A-Za-z0-9_'-][A-Za-z0-9_.'-]*)\.lean", path)
    if match:
        return match[1], re.sub(rb'[^A-Za-z0-9]', b'_', match[2])
    return None


def library_records(repo, *args):
    raw = subprocess.check_output(['git', '-C', repo, *args, '--', 'statements', 'reductions'], timeout=25)
    return raw.split(b'\0')[:-1]


@lru_cache(maxsize=1)
def unique_library_modules(repo, main):
    seen, ambiguous = set(), set()
    for entry in library_records(repo, 'ls-tree', '-rz', main):
        meta, path = entry.split(b'\t', 1)
        if meta.split()[0] not in (b'100644', b'100755'):
            return set()  # A symlink could change meaning when its target appears.
        if not path.endswith(b'.lean'):
            continue
        key = library_module(path)
        if key is None:
            return set()
        if key in seen:
            ambiguous.add(key)
        seen.add(key)
    return seen - ambiguous


@lru_cache(maxsize=128)
def independent_library_additions(repo, checked_base, main):
    """New unambiguous source paths, or None when a checked import may have changed."""
    if checked_base == main:
        return frozenset()
    changes = library_records(repo, 'diff', '--no-renames', '--name-status', '-z', checked_base, main)
    if not changes:
        return frozenset()
    if any(status != b'A' for status in changes[::2]):
        return None
    # A previously compiled import closure cannot depend on a then-absent module.
    # Require every added name to resolve to exactly one source on the new tip.
    unique = unique_library_modules(repo, main)
    additions = frozenset(changes[1::2])
    if all(library_module(path) in unique for path in additions):
        return additions
    return None


def lint_env(repo, main):
    """The environment for tools/lint.py with OMA_LINT_BASE, the main commit this check is against, so its
    already-proved rules see main's proofs (none in a sparse worktree). main unresolvable: without it (rules skipped)."""
    env = {k: v for k, v in os.environ.items() if k not in ('OMA_LINT_BASE', 'OMA_LINT_BASE_FILES')}
    try:
        sha = subprocess.run(['git', '-C', str(repo), 'rev-parse', '--verify', '-q', f'{main}^{{commit}}'],
                             capture_output=True, text=True, timeout=10).stdout.strip() if main else ''
    except (OSError, subprocess.SubprocessError):
        sha = ''
    if re.fullmatch(r'[0-9a-f]{40}', sha):
        env['OMA_LINT_BASE'] = sha
    return env


def inputs_match(repo, main, row, id_cache=None):
    """Retain the same lint policy and recheck the exact file at current main."""
    if git(repo, 'rev-parse', f'{main}:tools') != row['policy_tree']:
        return False
    if git(repo, 'rev-parse', f"{row['head']}:{row['path']}") != row['blob']:
        return False
    # The worker checkout identified these inputs at checked_base. Catalog or
    # proposal changes require a fresh ordinary review.
    if git(repo, 'diff', '--name-only', row['checked_base'], main, '--', 'data', 'content/proposals', 'content/physics/problems'):
        return False
    path = repo / row['path']
    if path.is_symlink() or path.parent.is_symlink():
        return False
    # A sparse worktree omits historical proofs. Its filesystem cannot tell
    # whether a proof already exists, or which bytes a replacement must beat.
    entry = git(repo, 'ls-tree', main, '--', row['path'])
    incumbent_oid = None
    if row['mode'] == 'new':
        if entry or path.exists():
            return False
    else:
        meta, _, filename = entry.partition('\t')
        match = re.fullmatch(r'100(?:644|755) blob ([0-9a-f]{40})', meta)
        if not match or filename != row['path']:
            return False
        incumbent_oid = match[1]
    original = path.read_bytes() if path.is_file() else None
    path.parent.mkdir(exist_ok=True)
    try:
        with path.open('wb') as out:
            subprocess.run(['git', '-C', repo, 'cat-file', 'blob', row['blob']], stdout=out, check=True, timeout=8)
        if incumbent_oid:
            with TemporaryDirectory(dir=repo.parent) as tmp:
                incumbent = Path(tmp) / 'old.lean'
                with incumbent.open('wb') as old:
                    subprocess.run(['git', '-C', repo, 'cat-file', 'blob', incumbent_oid],
                                   stdout=old, check=True, timeout=8)
                lengths = subprocess.check_output([sys.executable, '-I', 'tools/prooflen.py', incumbent, path],
                                                  cwd=repo, text=True, timeout=8)
                headers_ok = subprocess.run(
                    [sys.executable, '-I', 'tools/prooflen.py', '--check-headers', incumbent, path],
                    cwd=repo, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=8,
                ).returncode == 0
            if lengths.split()[:1] != ['shorter'] or not headers_ok:
                return False
        # The sole publisher passes the slots' long-tail ID index (lint.py --id-cache), shared by its pool workers.
        cache = ['--id-cache', str(id_cache)] if id_cache is not None else []
        result = subprocess.run([sys.executable, '-I', 'tools/lint.py', row['path'], 'data/catalog.json', *cache],
                                cwd=repo, capture_output=True, text=True, timeout=12, env=lint_env(repo, main))
        lint = json.loads(result.stdout)
        if result.returncode or lint.get('ok') is not True or lint.get('file') != row['path']:
            return False
        prerequisite = lint.get('prerequisite')
        if prerequisite:
            additions = independent_library_additions(repo, row['checked_base'], main)
            if additions is None or os.fsencode(prerequisite) in additions:
                return False
        return True
    finally:
        if original is None:
            path.unlink(missing_ok=True)
        else:
            path.write_bytes(original)


# The land audit (tools/land_audit.py). The durable row (merger_handoff.review) has no column for the checker, and its
# queue_row is the merger's canonical queue line (checked field by field by the merger and the store), so the mark is
# not carried in it: it is read from this runner's trusted batch verdict file that the queue row names
# (batch/<run id>/verdict.json, written by tools/batch_verdicts.sh from a trusted batch-check run only; its "checker"
# only tools/batch_check.sh remote_check writes). A batch row whose file is not on this runner (a cold runner) is not
# known, and BATCH_REMOTE (a variable of the batch checker's) may have been on: it is taken as a checking server's
# accept. Never landed while the stop holds; landed otherwise with a "Land-audit:" line that names no main, so the audit
# checks it all the same (a stock accept audited for nothing costs one check; a remote one missed costs the audit). The
# same holds for a file that is here but is not a valid accept of either checker (not a JSON object, empty, a verdict
# other than "accepted" (a fault, a rejection), a "checker" other than "remote"): only a stock accept (an accept with no
# "checker") lands unnamed. The trusted verdict is not fetched here: an artifact read in the publisher's path could
# stall every landing behind it.
STOP_FILE = '.github/land-audit-stop'


def land_audit_marks(root, rows):
    """(pr, head) -> env commit ('' when the server's accept names none) for a checking server's accept, None when not
    known (taken as one: held under the stop, named on a line otherwise). Keyed by head, not by pull request: two heads
    of one pull request can wait at once, each with its own verdict file (one a stock accept, one the server's)."""
    marks = {}
    for row in rows:
        fields = str(row.get('queue_row') or '').split('\t')
        if len(fields) != 8 or fields[7] != 'batch' or not re.fullmatch(r'b[1-9][0-9]*-[0-9a-f]{12}(?:-r[1-9][0-9]*)?', fields[0]):
            continue
        try:
            verdict = json.loads((root / 'batch' / fields[0] / 'verdict.json').read_text(encoding='utf-8'))
        except (OSError, ValueError):
            verdict = None
        if not isinstance(verdict, dict) or verdict.get('verdict') != 'accepted':
            marks[row['pr'], row['head']] = None   # (missing, unreadable, or no accept at all: not known)
        elif verdict.get('checker') == 'remote':
            env = verdict.get('env_commit')
            marks[row['pr'], row['head']] = env if isinstance(env, str) and OID.fullmatch(env) else ''
        elif 'checker' in verdict:
            marks[row['pr'], row['head']] = None   # (a checker this file should not name: not known)
    return marks


PATH_RESERVE_SH = Path(__file__).resolve().parent / 'path_reserve.sh'
SITE_REF_KEY = re.compile(r'c[0-9]{1,64}:([0-9]{1,18})')


def path_reserve_on(repo, main):
    """.github/path-reserve on `main` ("on" or "on <unix time>" until then; tools/path_reserve.sh path_reserve_on):
    the final reservation of every path pushed (Julian's P1, 19 Dec 13:36Z). Absent or unreadable: off."""
    try:
        if not git(repo, 'ls-tree', main, '--', '.github/path-reserve'):
            return False
        parts = git(repo, 'show', f'{main}:.github/path-reserve').split()
    except (subprocess.SubprocessError, OSError, UnicodeDecodeError):
        return False
    if not parts or parts[0] != 'on' or len(parts) > 2:
        return False
    return len(parts) == 1 or (re.fullmatch(r'[1-9][0-9]{9}', parts[1]) is not None and time.time() < int(parts[1]))


def reserve_paths(rows, holder='publisher'):
    """The final reservation (the site's sub_path_reserve, through tools/path_reserve.sh) of every path the rows land,
    right before the push: (held, answered). held: the rows with a path the site reserved for a receipt credited at
    acceptance (another receipt than a [site] row's own); answered False: no usable answer, nothing may be pushed."""
    args, owner = [], {}
    for row in rows:
        m = SITE_REF_KEY.fullmatch(str(row.get('ref_key', ''))) if row.get('lane') == 'site' else None
        for path in ([item['path'] for item in row['files']] if 'files' in row else [row['path']]):
            arg = f'{path}#{int(m[1])}' if m else path
            if path not in owner:
                args.append(arg)
            owner.setdefault(path, []).append(row)
    lost = set()
    with TemporaryDirectory() as scratch:
        out = Path(scratch) / 'lost.tsv'
        for start in range(0, len(args), 200):
            try:
                rc = subprocess.run(['bash', str(PATH_RESERVE_SH), 'reserve', holder, str(out), *args[start:start + 200]],
                                    timeout=150, stdout=subprocess.DEVNULL).returncode
            except (subprocess.SubprocessError, OSError):
                return [], False
            if rc not in (0, 1):
                return [], False
            if rc == 1:
                lost.update(line.split('\t', 1)[0] for line in out.read_text().splitlines() if line)
    held = []
    for path in sorted(lost):
        for row in owner.get(path, []):
            if all(row is not other for other in held):
                held.append(row)
    return held, True


def land_stopped(root, repo, main):
    """The stop on main (its tree read here); a tree that cannot be read counts while the switch is on or shadow."""
    try:
        return bool(git(repo, 'ls-tree', main, '--', STOP_FILE))
    except (OSError, subprocess.SubprocessError):
        try:
            word = ((root / 'base/.github/land-audit').read_text().split() or [''])[0]
        except OSError:
            word = ''
        return word in ('on', 'shadow')


def review_inputs(row):
    return (row['id'], row['pr'], row['head'], row['checked_base'], row['policy_tree'],
            row['blob'], row['path'], row['mode'])


def land_hold_mark(root, row):
    """done/landhold.<pr>.<head>, as tools/merger_loop.sh marks a review tools/verdict_one.sh land_audit_hold held: the
    row keeps its place at a handover whatever its age (tools/merger_order.sh), and the census lists its head for the
    batch checker's stock check at once (tools/batch_census.sh). A mark that cannot be written: the row is returned all
    the same (an ordinary return, as before)."""
    try:
        (root / 'done').mkdir(exist_ok=True)
        (root / 'done' / f"landhold.{int(row['pr'])}.{row['head']}").touch()
    except (OSError, KeyError, TypeError, ValueError):
        pass


def prepare(repo, github_repo, tips, rows, read, turn_clear, titles, scratch, returned=None, validated_inputs=None,
            audit=None, hold_root=None):
    """Plan an independently checked chain. Keep excluded rows available. audit: (land_audit_marks, whether main has
    the land audit's stop): a checking server's accept (or a row not known) is returned to review under the stop (and
    marked held, land_hold_mark, in hold_root), and named on a "Land-audit:" line of its commit otherwise."""
    main = tips[MAIN]
    marks, stopped = audit or ({}, False)
    if (not 1 <= len(rows) <= 64 or git(repo, 'rev-parse', 'HEAD') != main
            or git(repo, '--no-optional-locks', 'status', '--porcelain', '--', 'tools', 'data',
                   'content/proposals', 'content/physics/problems', 'proofs', 'statements', 'reductions', timeout=90)):
        raise ValueError('publisher requires a clean checkout of the proposed main tip')
    held = publication_guard.hold_list(repo, main)
    by_pr = {}
    paths = set()
    for row in rows:
        if (type(row['pr']) is not int or not 0 < row['pr'] < 10**9
                or not all(OID.fullmatch(row[key]) for key in ('head', 'checked_base', 'policy_tree', 'blob'))
                or not PATH.fullmatch(row['path']) or row['mode'] not in ('new', 'replace')
                or row['mode'] == 'replace' and not row['path'].startswith('proofs/')):
            raise ValueError('invalid pending review')
        if row['pr'] not in by_pr and row['path'] not in paths and turn_clear(row):
            by_pr[row['pr']] = row
            paths.add(row['path'])
    if not by_pr:
        return None
    members = [Revision(pr, row['head']) for pr, row in by_pr.items()]
    selected = publication_guard.planning_subset(github_repo, main, members, read, held)
    if selected is not None and returned is not None:
        selected_prs = {member.pr for member in selected}
        returned.extend(row for pr, row in by_pr.items() if pr not in selected_prs)
    if not selected:
        return None
    spool, results = scratch / 'requests', scratch / 'results'
    spool.mkdir()
    names = {}
    # Retain only successful file checks from the previous selection on this
    # immutable main. Spool growth still rebuilds and verifies the whole chain.
    previous = validated_inputs.copy() if validated_inputs is not None else set()
    if validated_inputs is not None:
        validated_inputs.clear()
    for member in selected:
        row = by_pr[member.pr]
        if stopped and (member.pr, row['head']) in marks:
            if hold_root is not None and OID.fullmatch(row['head']):
                land_hold_mark(hold_root, row)
            if returned is not None:
                returned.append(row)
            continue
        key = (main, review_inputs(row))
        try:
            if key not in previous and not inputs_match(repo, main, row):
                if returned is not None:
                    returned.append(row)
                continue
        except (OSError, ValueError, subprocess.SubprocessError):
            continue
        if validated_inputs is not None:
            validated_inputs.add(key)
        name = f"1.{member.pr}.1"
        message = f"{titles.get(member.pr) or row['path']} (#{member.pr})"
        if (member.pr, row['head']) in marks:   # (None, not known: the line all the same, with no main)
            env = marks[member.pr, row['head']]
            message += f"\n\nLand-audit: leanfast {row['path']}" + (f" {env}" if env else '')
        message = message.encode()
        (spool / name).write_text(f"{member.pr}\t{member.head}\t{row['path']}\t{row['mode']}\t1\t"
                                  f"{base64.b64encode(message).decode('ascii')}\t-\n")
        names[name] = row
    if not names:
        return None
    return build_chain(repo, tips, spool, results, names, returned)


def build_chain(repo, tips, spool, results, names, returned=None, batch=(), site=(), failed=None):
    """Build and verify the 2-parent chain for spooled members, in order, on tips[MAIN]; then (PB4) one 2-parent
    commit per [batch] row and ONE single-parent commit for every [site] row, journaled after the PR receipts."""
    main = tips[MAIN]
    if not names:
        return lane_chain(repo, tips, main, tips[JOURNAL], [], batch, site, failed)
    with results.open('w') as out:
        # C1e: 45 s up to 64 members (as before: the dedicated writer's and a width-60 chain), linear above.
        built = subprocess.run([sys.executable, '-I', repo / 'tools/group_commits.py', main, spool, *names],
                               cwd=repo.parent, stdout=out, timeout=45 if len(names) <= 64 else scaled(45, len(names)))
    if built.returncode:
        raise RuntimeError('verified group construction failed')
    records = [line.split('\t') for line in results.read_text().splitlines()]
    if [record[0] for record in records] != list(names) or any(r[1] not in ('OK', 'RULE') for r in records):
        raise ValueError('incomplete merge chain')
    merged = [(names[name], oid) for name, status, oid in records if status == 'OK']
    if returned is not None:
        returned.extend(names[name] for name, status, _ in records if status == 'RULE')
    if not merged:
        return lane_chain(repo, tips, main, tips[JOURNAL], [], batch, site, failed)
    tip = merged[-1][1]
    receipt = group_receipt.prepare_chain(str(repo), spool, results, main, tip, tips[JOURNAL])
    if batch or site:
        return lane_chain(repo, tips, tip, receipt, merged, batch, site, failed)
    return _pr_plan(repo, tips, tip, receipt, merged)


def lane_chain(repo, tips, tip, journal, merged, batch, site, failed=None):
    """The lane commits on top of the PR chain (tip) and their journal entry (receipt version 2: PR credit recovery
    reads none of it). The plan's members are PR rows, then [batch] rows, then [site] rows (one shared merge). A row
    whose commit cannot be built (or read back as exactly its files) is left out and added to `failed` (its lane gets it
    back); it never stops the rest of the push."""
    members = [dict(id=row['id'], head=row['head'], merge=oid) for row, oid in merged]
    landed = [row for row, _ in merged]
    base, lanes = tip, []
    unbuildable = (ValueError, subprocess.CalledProcessError)
    for row in batch:
        try:
            commit = lane_commit(repo, tip, row['files'], row['landing']['message'], row['head'])
        except unbuildable:
            if failed is None:
                raise
            failed.append(row)
            continue
        tip = commit
        members.append(dict(id=row['id'], head=row['head'], merge=tip))
        lanes.append(['batch', row['ref_key'], row['head'], tip])
        landed.append(row)
    site = list(site)
    if site:
        try:
            commit = lane_commit(repo, tip, [item for row in site for item in row['files']], site_message(site))
        except unbuildable:
            if failed is None:
                raise
            # Find the rows that break it, one at a time on the same tip; the others still land together.
            good = []
            for row in site:
                try:
                    lane_commit(repo, tip, [item for r in good + [row] for item in r['files']],
                                site_message(good + [row]))
                    good.append(row)
                except unbuildable:
                    failed.append(row)
            site, commit = good, None
            if site:
                commit = lane_commit(repo, tip, [item for row in site for item in row['files']], site_message(site))
        if site:
            tip = commit
            for row in site:
                members.append(dict(id=row['id'], head=row['head'], merge=tip))
                lanes.append(['site', row['ref_key'], row['head'], tip])
                landed.append(row)
    if not lanes:
        return _pr_plan(repo, tips, base, journal, merged) if merged else None
    confirmation = {'push_confirmed_main': tip} if writer_mirror.enabled() else {}
    journal = group_receipt.write_lane_receipt(str(repo), base, tip, lanes, journal, **confirmation)
    plan = dict(main_before=tips[MAIN], main_after=tip, journal_before=tips[JOURNAL], journal_after=journal,
                owner_before=tips[OWNER], owner_after=owner_commit(repo, tips[OWNER]), members=members)
    return plan, landed


def _pr_plan(repo, tips, tip, receipt, merged):
    plan = dict(main_before=tips[MAIN], main_after=tip, journal_before=tips[JOURNAL], journal_after=receipt,
                owner_before=tips[OWNER], owner_after=owner_commit(repo, tips[OWNER]),
                members=[dict(id=row['id'], head=row['head'], merge=oid) for row, oid in merged])
    return plan, [row for row, _ in merged]


PUBLISHED = re.compile(r"(statements|reductions)/[A-Za-z0-9_.'-]+\.lean")


def record_publications(root, repo, plan, now=None):
    """main's filed-early evidence for the sole publisher's landings (verdict_one.sh record_publication): every
    statement/reduction a confirmed plan put on main, with the merge commit that brought it, appended to
    $ROOT/publications.tsv in the same format ("<unix time>\t<merge>\t<path>\n") under the same lock (flock on the
    file, 5 s), a torn tail invalidated first. settled() calls it before the reviews are marked done, as the workers do.
    The merges are the plan's own commits (built in this repository); a path is the one its merge changed against its
    first parent. Returns the lines written; any failure returns None and must not stop the settle."""
    published = []
    for merge in dict.fromkeys(member.get('merge') for member in plan['members']):
        if not OID.fullmatch(merge or ''):
            return None
        changed = git(repo, 'diff-tree', '-r', '-z', '--no-renames', '--name-only', '--diff-filter=AM',
                      f'{merge}^1', merge)
        published.extend((merge, path) for path in changed.split('\0') if PUBLISHED.fullmatch(path))
    if not published:
        return []
    fd = os.open(Path(root) / 'publications.tsv', os.O_RDWR | os.O_APPEND | os.O_CREAT, 0o666)
    try:
        deadline = time.monotonic() + 5
        while True:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                if time.monotonic() >= deadline:
                    return None
                time.sleep(0.05)
        size = os.fstat(fd).st_size
        torn = size and os.pread(fd, 1, size - 1) != b'\n'
        stamp = int(now if now is not None else time.time())
        lines = [f'{stamp}\t{merge}\t{path}\n' for merge, path in published]
        os.write(fd, (('\t\n' if torn else '') + ''.join(lines)).encode())
        return lines
    finally:
        os.close(fd)


def current_plan():
    answer = store('SELECT row_to_json(a) FROM merger_handoff.attempt a;')
    return json.loads(answer) if answer else None


# C1e: how far back landed() (and group_receipt.recover) look for a plan's commits. A 200-row turn writes up to 7
# receipt segments plus a lane receipt, so 512 journal commits cover far fewer turns than at width 60. The first look is
# 512 deep exactly as before; only for the sole publisher (deep=True), and only when that whole window is read without
# the commit, is the window deepened to RECOVERY_DEPTH (every answer from inside 512 commits is the same, with the same
# commands; the dedicated writer, Phase B off, never deepens).
FIRST_DEPTH = 512
RECOVERY_DEPTH = 2048


def landed(repo, plan, tips, deep=False):
    """The plan's main and receipt are on the observed first-parent chains of main and the journal."""
    main, journal = tips[MAIN], tips[JOURNAL]
    if not journal or journal == plan['journal_before']:
        return False
    incomplete = None
    for ref, before, expected, observed in ((MAIN, plan.get('main_before'), plan['main_after'], main),
                                           (JOURNAL, plan.get('journal_before'), plan['journal_after'], journal)):
        if observed != expected:
            depth, timeout = FIRST_DEPTH, 25
            while True:
                try:
                    if not writer_mirror.enabled():
                        fetch_refs(repo, [ref], depth=depth, timeout=timeout)
                    elif observed not in local_commits(repo, {observed}):
                        raise writer_mirror.Hold('recovery history is not local; waiting for mirror')
                    chain = git(repo, 'log', '--first-parent', f'--max-count={depth}', '--format=%H', observed,
                                timeout=timeout).splitlines()
                    if expected in chain:
                        break
                    if writer_mirror.enabled() and before and before in chain:
                        return False  # expected is a strict descendant of before; it cannot be below it.
                    if not deep or len(chain) < depth or depth >= RECOVERY_DEPTH:
                        if writer_mirror.enabled():
                            # A capped scan (or a shallow boundary) is not proof of absence.
                            if not chain or len(chain) >= depth:
                                raise writer_mirror.Hold('recovery first-parent scan incomplete; attempt retained')
                            header = git(repo, 'cat-file', '-p', chain[-1], timeout=timeout).split('\n\n', 1)[0]
                            if any(line.startswith('parent ') for line in header.splitlines()):
                                raise writer_mirror.Hold('recovery first-parent scan incomplete; attempt retained')
                        return False
                except writer_mirror.Hold as error:
                    if not writer_mirror.enabled():
                        raise
                    incomplete = error
                    break  # The other ref may still prove the attempt absent.
                except (OSError, subprocess.SubprocessError):
                    if writer_mirror.enabled():
                        incomplete = writer_mirror.Hold('recovery history unavailable; attempt retained')
                        break
                    raise
                depth, timeout = RECOVERY_DEPTH, 60
    if incomplete is not None:
        raise incomplete
    return True


def store_members(query, members):
    """store() with its 8 s reply limit up to 64 members (as before); a wider stage or confirm (up to 1,500 members:
    035's per-member checks) gets 8 s plus 1 s per 50 members, so a slow but complete answer is not an ambiguous one."""
    return store(query) if members <= 64 else store(query, timeout=8 + members // 50)


def reconcile(repo, plan, tips, deep=False):
    """Confirm only an observed receipt and first-parent main chain."""
    return landed(repo, plan, tips, deep) and store_members(
        f"SET synchronous_commit = on;\nSELECT merger_handoff.confirm({literal(plan['main_after'])}, "
        f"{literal(plan['journal_after'])});", len(plan.get('members') or ())) == 't'


def publish(repo, github_repo, plan, rows, root, read, turn_clear, transport=None, deferred=None):
    """Publish under the same lock as every ordinary main update."""
    before = {MAIN: plan['main_before'], JOURNAL: plan['journal_before'], OWNER: plan['owner_before']}
    after = {MAIN: plan['main_after'], JOURNAL: plan['journal_after'], OWNER: plan['owner_after']}
    if ((root / 'budget_low').exists() or (root / 'writer-stop').exists()
            or not git(repo, 'ls-tree', before[MAIN], '--', 'tools/merge_by_git')
            or store('SELECT merger_handoff.cooled_down();') != 't'
            or remote_tips(repo) != before or not all(turn_clear(row) for row in rows)):
        return False
    members = [Revision(row['pr'], row['head']) for row in rows]
    held = publication_guard.hold_list(repo, before[MAIN])
    if not publication_guard.eligible_chain(github_repo, before[MAIN], members, read, held, deferred):
        return False
    if (root / 'budget_low').exists() or (root / 'writer-stop').exists():
        return False
    wire = literal(json.dumps(plan, separators=(',', ':')))
    if store(f'SET synchronous_commit = on;\nSELECT merger_handoff.stage({wire}::jsonb);') != 't':
        return False
    # The staged attempt survives a lost reply. Reconcile it before opening
    # any subsequent transport, including after a runner handover.
    transport = transport or (lambda *args: git(repo, *args, timeout=35))
    try:
        transport('-c', 'push.negotiate=true', 'push', '--quiet', '--atomic',
                  *(f'--force-with-lease={ref}:{before[ref] or ""}' for ref in REFS), 'origin',
                  *(f'{after[ref]}:{ref}' for ref in REFS))
    except subprocess.SubprocessError:
        pass
    return reconcile(repo, plan, remote_tips(repo))


@contextmanager
def exclusive(path):
    # Publication is opportunistic. A live ordinary writer keeps the lock.
    with path.open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            yield False
        else:
            yield True


def control(root, deadline):
    directory = root / 'base/.github'
    if not (root / 'base/tools/merge_by_git').is_file():
        return None
    if publisher_control(root, deadline):
        return None  # PB3: the sole publisher owns main. The dedicated writer drains.
    try:
        mode, slots, expiry, *width = (directory / 'merger-dedicated-writer').read_text().split()
        if mode == 'use' and re.fullmatch(r'pr-[1-9][0-9]*', expiry):
            expiry = (root / f'writer-{expiry}.until').read_text().strip()
        order, order_end = (directory / 'merger-review-order').read_text().split()
    except (FileNotFoundError, ValueError):
        return None
    cap = width[0] if width else '32'
    if (mode != 'use' or order != 'use' or len(width) > 1 or cap not in ('32', '48', '64')
            or not re.fullmatch(r'[1-9][0-9]?', slots)
            or not all(re.fullmatch(r'[1-9][0-9]{9}', stamp) for stamp in (expiry, order_end))):
        return None
    until = min(int(expiry), int(order_end), deadline)
    return (int(cap), until) if time.time() < until else None


def admission(root, until=None):
    grant = root / 'writer-publisher-ready'
    if until is None:
        grant.unlink(missing_ok=True)
    stamp = 'NULL' if until is None else f'to_timestamp({int(until)})'
    if store(f'SELECT merger_handoff.admission({stamp});') != 't':
        raise RuntimeError('could not update durable admission')
    if until is not None:
        write(grant, str(min(int(time.time()) + 70, until)) + '\n')


def fence(repo, tips):
    """Move the owner ref to a new commit of this publisher's. A push that fails may still have landed (its reply lost),
    so the remote is read either way: the replacement there is a fence. Otherwise the push's own error is raised, marked
    fence_push (100640b swallowed it and raised a plain RuntimeError, which run() retried every 5 s with no backoff:
    ls-remote, fetch, push and ls-remote again, 2,880 GitHub calls an hour under HTTP 429), so the caller backs off
    as for a refused read (SolePublisher.remote_failed, kept on disk)."""
    before = tips[OWNER]
    if before and not (writer_mirror.enabled() and before in local_commits(repo, {before})):
        fetch_refs(repo, [OWNER])
    replacement = owner_commit(repo, before)
    failure = None
    try:
        git(repo, 'push', '--quiet', f'--force-with-lease={OWNER}:{before or ""}', 'origin', f'{replacement}:{OWNER}')
    except subprocess.SubprocessError as error:
        failure = error
    if remote_tips(repo, require_owner=False)[OWNER] != replacement:
        if failure is not None:
            failure.fence_push = True
            raise failure
        raise RuntimeError('could not fence the previous publisher')
    return replacement


# C1e: the widths the timeouts below were sized for (CHAIN_WIDTH, 60 members or refs); wider turns scale them linearly.
BASE_WIDTH = 60


def width_scale(count):
    """1 up to BASE_WIDTH members (or refs): every timeout is then exactly the base one; linear above."""
    return max(1.0, count / BASE_WIDTH)


def scaled(seconds, count):
    return int(round(seconds * width_scale(count)))


def fetch_refs(repo, refs, *, depth=1, timeout=35):
    if writer_mirror.enabled():
        # Only cold fencing/recovery uses this helper in mirror mode. Never
        # truncate the persistent repo's history with a shallow fetch.
        writer_mirror.git(repo, 'fetch', '--quiet', '--no-tags', '--no-write-fetch-head', 'origin', *refs,
                          timeout=timeout)
        return
    # Give Git and its transport a chance to release shallow.lock on timeout.
    # SIGKILL of just the parent can strand both the lock and a descendant.
    command = ['git', '-C', str(repo), 'fetch', '--quiet', '--no-tags', '--no-write-fetch-head',
               f'--depth={depth}', 'origin', *refs]
    result = subprocess.run(['timeout', '-k', '5', str(timeout), *command], stderr=subprocess.PIPE,
                            text=True, errors='replace', env=dict(os.environ, LC_ALL='C'))
    if result.stderr:
        sys.stderr.write(result.stderr)
    if result.returncode in (124, 137, -9):
        raise subprocess.TimeoutExpired(command, timeout)
    result.check_returncode()


def local_commits(repo, oids):
    ordered = sorted(oids)
    if not ordered:
        return set()
    if any(not OID.fullmatch(oid) for oid in ordered):
        raise ValueError('invalid publication object')
    if writer_mirror.enabled() and not (Path(repo) / '.git').exists():
        return set()
    records = git(repo, '--no-lazy-fetch', 'cat-file', '--batch-check=%(objectname) %(objecttype)',
                  data='\n'.join(ordered) + '\n').splitlines()
    return {oid for oid, record in zip(ordered, records, strict=True) if record == f'{oid} commit'}


def fetch_inputs(repo, tip_refs, refs, wide=False, missed=None):
    # A pull ref can disappear between review and fetch. Git names it precisely.
    # Retry all its neighbours together once before using the bounded fallback.
    # missed: a list the refs not fetched for any reason but a vanished ref (an HTTP error such as 429, a refs not tried
    # by the bounded fallback) are appended to: the sole publisher lets their rows wait instead of returning them.
    for _ in range(2):
        requested = tip_refs + sorted(refs)
        if not requested:
            return
        try:
            # C1e (wide: a control width over 60): 35 s per BASE_WIDTH refs (a 200-row turn's heads in one fetch).
            if wide:
                fetch_refs(repo, requested, timeout=scaled(35, len(requested)))
            else:
                fetch_refs(repo, requested)
            return
        except subprocess.CalledProcessError as err:
            if not refs or (repo / '.git/shallow.lock').exists():
                raise
            missing = re.search(r"^fatal: couldn't find remote ref (refs/pull/[1-9][0-9]*/head)$",
                                err.stderr or '', re.MULTILINE)
            if not missing or missing[1] not in refs:
                break
            refs = refs - {missing[1]}
    if tip_refs:
        fetch_refs(repo, tip_refs)
    # The bounded fallback: 4 single fetches (wide: 4 per BASE_WIDTH refs, so a 200-row turn with one vanished pull ref
    # does not return all but 4 of its rows).
    tried = sorted(refs)[:max(4, -(-4 * len(refs) // BASE_WIDTH)) if wide else 4]
    if missed is not None:
        missed.extend(sorted(refs)[len(tried):])
    for item in tried:
        try:
            fetch_refs(repo, [item])
        except subprocess.CalledProcessError as err:
            if (repo / '.git/shallow.lock').exists():
                raise
            if missed is not None and "couldn't find remote ref" not in (err.stderr or ''):
                missed.append(item)


FETCH_CHUNK = 16          # Refs per fetch for the sole publisher (checkout_inputs chunk=): a slow fetch costs its own.
FETCH_CHUNK_TIMEOUTS = 2  # Transient chunk failures (any but a named ref) in a pass: the pass's other refs wait.
FETCH_TURN_CALLS = 8      # GitHub fetches of candidate refs per turn (OMA_PUBLISHER_FETCH_CALLS; the tips are apart).
FETCH_LANE_CALLS = 2      # More fetches a turn that only lane objects and checked bases may use (PR rows cannot).
FETCH_LANE_CHUNK = 50     # Lane refs (staging tags, [batch] heads, checked bases) per fetch.
FETCH_RETRY_EVERY = 4     # One row in this many of a pass's fetch order is a row that missed before (fetch_places).
FETCH_RECONCILE = 60      # Seconds between store reads for waits whose rows the (limited) frontier does not show.
# A sole publisher row whose head or checked base GitHub did not send for a transient reason (a timeout, HTTP 429 or
# 5xx, or not tried: the turn's budget, the publisher's backoff, a stop on 429) is not returned to review (a whole new
# review and offer, and more GitHub reads): it stays undecided, keeps its place on its path (scan_candidates), and is
# left out of selection for at least one gap, longer after each miss (FETCH_DEFER_SECONDS doubling, FETCH_DEFER_MAX).
# A row still not fetched FETCH_DEFER_LIMIT seconds after its first such miss goes back to review. That deadline is
# kept across passes, pauses and restarts (FETCH_WAITS) and cleared only by a fetch or a confirmed return.
FETCH_DEFER_SECONDS = 30
FETCH_DEFER_MAX = 300
FETCH_DEFER_LIMIT = 900
FETCH_BACKOFF_MIN = 30    # After a transient failure no candidate ref is fetched for this long, doubling ...
FETCH_BACKOFF_MAX = 600   # ... up to this, until a pass fetches without one.
# While the merger runs (merger_active: its dispatcher rewrote <root>/busy within MERGER_ACTIVE_SECONDS) the backoff
# stops at FETCH_BACKOFF_MERGER instead (OMA_PUBLISHER_BACKOFF_MAX_MERGER, kept within FETCH_BACKOFF_MIN..MAX): the rows
# its review slots offer wait FETCH_DEFER_LIMIT at most, and on Dec 19 a 600 s backoff kept the publisher offline for
# 1,674 of 1,801 s. With no merger running the ceiling stays FETCH_BACKOFF_MAX.
FETCH_BACKOFF_MERGER = 120
# An HTTP 429 (fetch_error 'rate') is GitHub throttling: its backoff keeps the FETCH_BACKOFF_MAX ceiling whether or not
# the merger runs (180/360/600 s from a 180 s gap, not 120/120/120), is kept on disk with its class ('backoff_kind' in
# FETCH_WAITS, kept when merged with another process's backoff of another kind), is never shortened to the merger
# ceiling (clamp_backoff), and lasts until a fetch comes (the tips fetched alone count) or, once it has run out, a
# push lands (note_published). Its end is drawn up to FETCH_BACKOFF_JITTER of the backoff later, so the publisher does
# not ask GitHub in step with other clients.
FETCH_BACKOFF_JITTER = 0.2
MERGER_BUSY = 'busy'      # tools/merger_loop.sh: the dispatcher writes its running reviews there on every pass.
MERGER_BUSY_READS = 3     # Reads of a fresh but empty busy file (caught between the dispatcher's truncate and write).
MERGER_ACTIVE_SECONDS = 300
# An ls-remote that failed so does not keep the candidate fetch off (SolePublisher.direct_fetch): the fetch is still
# tried, by name and sha, and the publisher backs off only when the fetch fails too (on Dec 19 every 25 s ls-remote
# timeout started a backoff with no fetch tried). An HTTP 429 ('rate') or an unexplained refusal ('error') of the
# ls-remote backs off at once, as before.
DIRECT_FETCH_KINDS = frozenset({'timeout', 'server', 'network'})
DIRECT_FETCH_PACE = 30    # Seconds to the next ls-remote after a direct fetch that came (a fixed pace, not doubled).
FETCH_WAITS = 'publisher-fetch-waits.json'
FETCH_WAITS_LOCK = 'publisher-fetch-waits.lock'   # Held while FETCH_WAITS is read, merged, written (save_fetch_waits).
FETCH_STATUS = re.compile(r'(?:returned error:|HTTP)\s*(429|5[0-9][0-9])\b')
FETCH_RATE = re.compile(r'too many requests|rate limit|abuse detection', re.IGNORECASE)
# The transport, not a ref: resets, DNS, TLS, HTTP/2, a dropped connection. Transient, never split ref by ref.
FETCH_NETWORK = re.compile(r'connection reset|recv failure|send failure|could not resolve|failed to connect|'
                           r'connection refused|connection timed out|operation timed out|timed out after|'
                           r'\bssl|\btls\b|gnutls|http/2|http2|stream error|early eof|unexpected disconnect|'
                           r'hung up unexpectedly|'
                           r'empty reply|transfer closed|network is unreachable|broken pipe', re.IGNORECASE)
FETCH_GONE = re.compile(r"^fatal: couldn't find remote ref (refs/[^\s]+)$", re.MULTILINE)
FETCH_REFUSED = re.compile(r'(?:not our ref|unadvertised object) ([0-9a-f]{40})\b')


def wait_key(row):
    """A fetch wait's key: the store row and its offer. 035 offer() updates a row offered again in place (same id) with
    a new offered_at, so a row offered again after a return starts a new wait instead of inheriting the old deadline."""
    return int(row['id']), str(row.get('offered_at') or '')


def fetch_calls():
    """OMA_PUBLISHER_FETCH_CALLS: GitHub fetches of candidate refs per turn (default FETCH_TURN_CALLS)."""
    return _knob('OMA_PUBLISHER_FETCH_CALLS', FETCH_TURN_CALLS)


def merger_active(root, now=None):
    """Whether the merger runs: its dispatcher (tools/merger_loop.sh) rewrites <root>/busy, the count of its running
    reviews, on every pass. Absent, unreadable, not a count, or older than MERGER_ACTIVE_SECONDS (a stopped or napping
    loop): no."""
    path = Path(root) / MERGER_BUSY
    now = time.time() if now is None else now
    for attempt in range(MERGER_BUSY_READS):
        try:
            age = now - path.stat().st_mtime
            text = path.read_text().strip()
        except (OSError, ValueError):
            return False
        if age > MERGER_ACTIVE_SECONDS:
            return False
        # merger_loop.sh rewrites the file in place (`echo > busy`): a read between its truncate and its write sees
        # it fresh and empty. Read again shortly instead of taking the merger as stopped for that moment.
        if text or attempt + 1 == MERGER_BUSY_READS:
            break
        time.sleep(0.05)
    return re.fullmatch(r'[0-9]{1,6}', text) is not None


def backoff_ceiling(root):
    """The longest fetch backoff now: FETCH_BACKOFF_MERGER (OMA_PUBLISHER_BACKOFF_MAX_MERGER, within FETCH_BACKOFF_MIN
    and FETCH_BACKOFF_MAX) while the merger runs, FETCH_BACKOFF_MAX otherwise."""
    if not merger_active(root):
        return FETCH_BACKOFF_MAX
    knob = _knob('OMA_PUBLISHER_BACKOFF_MAX_MERGER', FETCH_BACKOFF_MERGER)
    return max(FETCH_BACKOFF_MIN, min(FETCH_BACKOFF_MAX, knob))


def ref_order(ref):
    """Pull refs by number (refs/pull/9999/head before refs/pull/10000/head), then any other ref or sha by name."""
    match = re.fullmatch(r'refs/pull/([0-9]+)/head', ref)
    return (0, int(match[1]), '') if match else (1, 0, ref)


def _stderr(error):
    text = getattr(error, 'stderr', None) or ''
    return text.decode('utf-8', 'replace') if isinstance(text, bytes) else str(text)


def fetch_error(error, refs=()):
    """'refused' only when Git names one of `refs` (a vanished pull ref: "couldn't find remote ref", or a sha GitHub
    does not serve: "not our ref"): those go back at once. Anything else is transient and its rows wait: 'timeout',
    'rate' (HTTP 429, a secondary rate limit or abuse detection, whatever its status), 'server' (HTTP 5xx), 'network'
    (a reset, DNS, TLS, HTTP/2, an early EOF: the transport) and 'error' (any other error that names no ref, such as a
    plain 403: a chunk that fails so is split to find the refs that do come, fetch_chunk)."""
    if writer_mirror.rate_limited(getattr(error, 'returncode', 1), getattr(error, 'stdout', None),
                                  getattr(error, 'stderr', None)):
        return 'rate'
    if isinstance(error, subprocess.TimeoutExpired):
        return 'timeout'
    if refused_refs(error, refs):
        return 'refused'
    text = _stderr(error)
    codes = FETCH_STATUS.findall(text)
    if not writer_mirror.enabled() and ('429' in codes or FETCH_RATE.search(text)):
        return 'rate'
    if codes:
        return 'server'
    return 'network' if FETCH_NETWORK.search(text) else 'error'


def refused_refs(error, refs):
    """The refs among `refs` that Git names as gone (a vanished pull ref) or not served (not our ref)."""
    if writer_mirror.rate_limited(getattr(error, 'returncode', 1), getattr(error, 'stdout', None),
                                  getattr(error, 'stderr', None)):
        return set()
    text = _stderr(error)
    return (set(FETCH_GONE.findall(text)) | set(FETCH_REFUSED.findall(text))) & set(refs)


class FetchBudget:
    """The sole publisher's GitHub fetches of candidate refs from one turn to the next: at most `calls` fetches for PR
    rows and `lane_calls` more that only lane fetches (lane()) may use, none before `not_before` (the publisher-wide
    backoff), none after a stop (HTTP 429), and one per ref: a ref tried already in the window is not fetched again
    before the next turn (a checked base shared by many rows is fetched once). blocked(): the backoff or a stop, under
    which not even the publication tips are fetched."""

    def __init__(self, calls=None, not_before=0.0, lane_calls=FETCH_LANE_CALLS):
        self.calls = fetch_calls() if calls is None else calls
        self.lane_calls = lane_calls
        self.not_before = not_before
        self.used = 0
        self.stopped = None
        self.tried = set()

    def blocked(self):
        not_before = self.not_before if isinstance(self.not_before, (int, float)) else 0.0
        return self.stopped is not None or (math.isfinite(not_before) and time.time() < not_before)

    def open(self):
        return not self.blocked() and self.used < self.calls

    def spend(self, refs):
        self.used += 1
        self.tried.update(refs)

    def stop(self, reason):
        self.stopped = self.stopped or reason

    def lane(self):
        """The same budget (calls, backoff, stop, refs tried) as lane fetches see it: with the lane calls."""
        return _LaneBudget(self)


class _LaneBudget:
    def __init__(self, budget):
        self.budget = budget

    @property
    def tried(self):
        return self.budget.tried

    def blocked(self):
        return self.budget.blocked()

    def open(self):
        budget = self.budget
        return not budget.blocked() and budget.used < budget.calls + budget.lane_calls

    def spend(self, refs):
        self.budget.spend(refs)

    def stop(self, reason):
        self.budget.stop(reason)


@dataclass
class FetchOutcome:
    gone: set = field(default_factory=set)       # Named by Git as gone for good (vanished pull ref, not our ref).
    waiting: set = field(default_factory=set)    # Not fetched for now (transient failure, or not tried): rows wait.
    attempted: set = field(default_factory=set)  # The waiting refs a failed fetch did send (a row's miss count).
    failures: list = field(default_factory=list)  # fetch_error() kinds, one per failed fetch (a split chunk: none).
    sent: int = 0                                # Fetches sent (the tips fetched alone count too: fetch_tips).
    tips: int = 0                                # Of those, the tips fetched alone that came (never end a 429's).
    held: bool = False                           # The tips were not fetched (the budget was blocked): nothing ready.

    def merge(self, other):
        self.gone |= other.gone
        self.waiting |= other.waiting - other.gone
        self.attempted |= other.attempted
        self.failures += other.failures
        self.sent += other.sent
        self.tips += other.tips
        self.held = self.held or other.held


def _fetch_refs_sized(repo, requested, wide):
    if wide:
        fetch_refs(repo, requested, timeout=scaled(35, len(requested)))
    else:
        fetch_refs(repo, requested)


def fetch_chunk(repo, tips, part, wide, budget, outcome):
    """One chunk of candidate refs (and the tips, with the first). None when done (each ref fetched, or named by Git as
    gone and recorded in outcome.gone, which no later failure of the chunk overrides, or left in outcome.waiting), or
    (kind, refs left) after a transient failure: a timeout, HTTP 429 or 5xx, the transport, or an error that names no
    ref. A ref Git names is gone and the rest is sent again, within the budget and twice at most; refs left after that
    wait for a later pass. An error that names no ref and is none of those (kind 'error': say a 403 one ref earns) is
    not the transport: the chunk is split in halves within the budget (split_chunk), so one such ref holds back only
    itself; when a half came, GitHub answers and no failure is counted (no backoff), the refs left wait."""
    pending = list(part)
    for attempt in range(3):
        if attempt and not budget.open():
            break
        budget.spend(pending)
        outcome.sent += 1
        try:
            _fetch_refs_sized(repo, list(tips) + pending, wide)
            return None
        except subprocess.TimeoutExpired:
            if (repo / '.git/shallow.lock').exists():
                raise
            return 'timeout', pending
        except subprocess.CalledProcessError as error:
            if (repo / '.git/shallow.lock').exists():
                raise
            named = refused_refs(error, pending)
            if not named:
                kind = fetch_error(error)
                if kind != 'error' or len(pending) < 2 or not budget.open():
                    return kind, pending
                left, came, stop = split_chunk(repo, pending, wide, budget, outcome)
                if stop is not None or not came:
                    return stop or kind, left
                outcome.attempted.update(left)
                pending = left   # (they wait below)
                break
            outcome.gone |= named
            pending = [ref for ref in pending if ref not in named]
            if not pending:
                break
    outcome.waiting.update(pending)   # Not sent again now (the budget, or named refusals kept coming): a later pass.
    fetch_tips(repo, tips, budget, outcome)
    return None


def _send_part(repo, refs, wide, budget, outcome):
    """One fetch of `refs` alone within the budget: ('ok', []), ('named', refs left: Git named the others gone), or
    (fetch_error kind, refs)."""
    budget.spend(refs)
    outcome.sent += 1
    try:
        _fetch_refs_sized(repo, list(refs), wide)
        return 'ok', []
    except subprocess.TimeoutExpired:
        if (repo / '.git/shallow.lock').exists():
            raise
        return 'timeout', list(refs)
    except subprocess.CalledProcessError as error:
        if (repo / '.git/shallow.lock').exists():
            raise
        named = refused_refs(error, refs)
        if named:
            outcome.gone |= named
            return 'named', [ref for ref in refs if ref not in named]
        return fetch_error(error), list(refs)


def split_chunk(repo, refs, wide, budget, outcome):
    """`refs` failed together with an error that names none of them (kind 'error'): fetch both halves, each sent on its
    own within the budget (nothing is inferred from the whole's failure, so no ref is left without being sent), and
    split again only a half that failed so while the other came. Both halves failing so with nothing come is a global
    refusal (a 401/403 for every ref): the split stops there (3 fetches, not one per level down to single refs).
    (refs left, whether any came, the kind of a failure that ends the split: a transient one, or 'error' for a global
    refusal; its refs and those not tried are left)."""
    if len(refs) < 2:
        return list(refs), False, None
    middle = len(refs) // 2
    halves, left, came, failed = [list(refs[:middle]), list(refs[middle:])], [], False, []
    for index, half in enumerate(halves):
        if not budget.open():
            left += [ref for rest in halves[index:] for ref in rest]
            return left + [ref for part in failed for ref in part], came, None
        status, rest = _send_part(repo, half, wide, budget, outcome)
        if status == 'ok':
            came = True
        elif status == 'named':
            left += rest   # (not sent again now: they wait for a later pass)
        elif status == 'error':
            failed.append(half)
        else:
            left += rest + [ref for later in halves[index + 1:] for ref in later]
            return left + [ref for part in failed for ref in part], came, status
    if len(failed) == 2:
        return left + failed[0] + failed[1], False, 'error'
    for index, half in enumerate(failed):
        more, also, stop = split_chunk(repo, half, wide, budget, outcome)
        left += more
        came = came or also
        if stop is not None:
            return left + [ref for part in failed[index + 1:] for ref in part], came, stop
    return left, came, None


def fetch_tips(repo, tips, budget, outcome):
    """The publication tips alone, unless the budget is blocked (the backoff, a stop on 429): then they are not asked
    for and outcome.held says so (nothing is prepared without main; the rows wait, nothing is returned for it). Tips
    that came count as a fetch sent (outcome.sent): GitHub answered, so a pass whose candidates all came from the review
    checkouts still ends a backoff that has run out (note_fetch); never an HTTP 429's (outcome.tips): main coming says
    nothing of the refs GitHub throttled."""
    if not tips:
        return
    if budget.blocked():
        outcome.held = True
        return
    fetch_refs(repo, tips)
    outcome.sent += 1
    outcome.tips += 1


def fetch_in_chunks(repo, tip_refs, refs, size, wide=False, budget=None, order=None):
    """The sole publisher's fetch of `refs` in chunks of `size` (the publication tips go with the first one, so a pass
    whose refs fit in one chunk fetches as fetch_inputs does), sorted by `order` (the caller's: SolePublisher.fetch_places,
    a row's head and base together, rows that missed before interleaved). Returns a FetchOutcome. A transient failure (a timeout, HTTP 429, 5xx, or an error that names
    no ref) is never retried ref by ref; after FETCH_CHUNK_TIMEOUTS of them in the pass (never reset) the other chunks are not tried, and HTTP 429
    stops every fetch of the budget's turn. A ref already tried in the turn (budget.tried) is not sent again: it waits.
    Refs go by `order`, then by ref_order (pull refs by number). While the budget is blocked (the backoff, a stop) the
    tips are not fetched either (outcome.held). Still raised: a timeout while shallow.lock remains (the run loop
    restarts in a fresh checkout), and any failure of the tips alone (nothing can be prepared without main)."""
    budget = budget if budget is not None else FetchBudget(calls=1 << 30)
    outcome = FetchOutcome()
    try:
        _fetch_in_chunks(repo, tip_refs, refs, size, wide, budget, order, outcome)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
        # Raised (the tips failed, or shallow.lock): what the chunks before found is kept with the error, so a ref Git
        # named as gone still sends its row back instead of leaving it to wait (checkout_inputs merges it).
        outcome.waiting -= outcome.gone
        error.fetch_outcome = outcome
        raise
    outcome.waiting -= outcome.gone
    return outcome


def _fetch_in_chunks(repo, tip_refs, refs, size, wide, budget, order, outcome):
    outcome.waiting.update(ref for ref in refs if ref in budget.tried)
    todo = [ref for ref in refs if ref not in budget.tried]
    ordered = sorted(todo, key=order) if order else sorted(todo, key=ref_order)
    parts = [ordered[start:start + size] for start in range(0, len(ordered), size)]
    tips, failures = list(tip_refs), 0
    if tips and budget.blocked():
        fetch_tips(repo, tips, budget, outcome)   # (held: the backoff or a stop, not even the tips)
        tips = []
    for part in parts:
        if failures >= FETCH_CHUNK_TIMEOUTS or not budget.open():
            outcome.waiting.update(part)
            continue
        result = fetch_chunk(repo, tips, part, wide, budget, outcome)
        if result is not None:
            kind, left = result
            failures += 1
            outcome.failures.append(kind)
            outcome.waiting.update(left)
            outcome.attempted.update(left)
            if kind == 'rate':
                budget.stop('HTTP 429')
            # main's objects alone, unless the budget is now blocked (a 429): a failure here ends the pass, as before.
            fetch_tips(repo, tips, budget, outcome)
        tips = []
    fetch_tips(repo, tips, budget, outcome)


def import_review_objects(repo, root, missing):
    """Copy exact commits from local checkouts in one shallow pack before going to GitHub.

    Only the temporary bare repository borrows object stores. No worker refs,
    configuration, hooks or paths from review rows enter the publisher.
    """
    if not missing or len(missing) > 129 or not all(OID.fullmatch(oid) for oid in missing):
        return set()
    root = root.resolve()
    stores = []
    for name in ['base', *(f'base_{i}' for i in range(1, 57))]:
        objects = root / name / '.git' / 'objects'
        if (objects.is_dir() and objects.resolve() == objects
                and not (objects / 'info/alternates').is_symlink()
                and not (objects / 'info/alternates').exists()):
            stores.append(objects)
    if not stores or any(c in str(root) for c in '\r\n'):
        return set()
    with TemporaryDirectory(dir=repo.parent, prefix='review-pack-') as tmp:
        stage = Path(tmp)
        git(stage, 'init', '--bare', '--quiet', '--template=', timeout=3)
        (stage / 'objects/info/alternates').write_text(''.join(f'{path}\n' for path in stores))
        found = local_commits(stage, missing)
        if not found:
            return set()
        refs = []
        for oid in sorted(found):
            ref = f'refs/heads/{oid}'
            (stage / ref).write_text(oid + '\n')
            refs.append(ref)
        (stage / 'shallow').write_text(''.join(f'{oid}\n' for oid in sorted(found)))
        result = subprocess.run([
            'timeout', '-k', '2', '12', 'git', '--no-lazy-fetch', '-C', repo,
            '-c', 'protocol.allow=never', '-c', 'protocol.file.allow=always',
            'fetch', '--quiet', '--depth=1', '--no-tags', '--no-write-fetch-head',
            '--no-recurse-submodules', stage.as_uri(), *refs], capture_output=True)
        if result.returncode:
            return set()
    return local_commits(repo, found)


def checkout_inputs(repo, tips, candidates, root=None, wide=False, chunk=None, report=None, budget=None, order=None):
    """Make main and the candidates' heads and checked bases local; the candidates whose inputs are all here.
    root: copy exact commits from the review checkouts under it first (import_review_objects: objects only, by sha).
    chunk: fetch the rest from GitHub `chunk` refs at a time within `budget`, sorted by `order`, and degrade on
    transient failures (fetch_in_chunks); what happened to each ref is merged into the FetchOutcome `report` (held: the
    budget was blocked and main is not here, so no candidate is returned). Without chunk: one fetch (fetch_inputs),
    whose timeout is raised."""
    required = {oid for oid in tips.values() if oid}
    for row in candidates:
        required.update((row['head'], row['checked_base']))
    present = local_commits(repo, required)
    if writer_mirror.enabled():
        # Mirror turns import all inputs together before calling preparation.
        # No per-PR fetch, fallback, or missing-object return-to-review here.
        if any(oid and oid not in present for oid in tips.values()):
            raise writer_mirror.Hold('publication objects are not local')
        if writer_mirror.git(repo, 'rev-parse', 'HEAD') != tips[MAIN]:
            writer_mirror.git(repo, 'switch', '--quiet', '--detach', tips[MAIN], timeout=SWITCH_SECONDS)
        return [row for row in candidates if row['head'] in present and row['checked_base'] in present]
    # The checked revisions and main are immutable inputs to preparation only.
    # Both planning and the final locked push still require live GitHub evidence.
    reusable = {tips[MAIN]} | {row[k] for row in candidates for k in ('head', 'checked_base')}
    if root is not None and reusable - present:
        wanted = sorted(reusable - present)
        # import_review_objects takes at most 129 commits a call (a wide turn has up to two per row).
        step = 128 if chunk is not None else len(wanted)
        copied = set()
        for start in range(0, len(wanted), step):
            try:
                copied |= import_review_objects(repo, root, set(wanted[start:start + step]))
            except (OSError, RuntimeError, ValueError, subprocess.SubprocessError):
                pass
        if copied:
            print(f'durable writer: local objects {len(copied)}/{len(reusable - present)}', flush=True)
            present.update(copied)
    tip_refs = [ref for ref in REFS if tips[ref] and tips[ref] not in present]
    refs = set()
    for row in candidates:
        if row['head'] not in present:
            refs.add(f"refs/pull/{row['pr']}/head")
        if row['checked_base'] not in present:
            refs.add(row['checked_base'])
    if tip_refs or refs:
        if chunk is None:
            fetch_inputs(repo, tip_refs, refs, wide)
        else:
            try:
                outcome = fetch_in_chunks(repo, tip_refs, refs, chunk, wide, budget, order)
            except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
                if report is not None and getattr(error, 'fetch_outcome', None) is not None:
                    report.merge(error.fetch_outcome)   # (the refs Git named as gone before the tips failed)
                raise
            if report is not None:
                report.merge(outcome)
        present.update(local_commits(repo, required - present))
        if chunk is not None and outcome.held and any(oid and oid not in present for oid in tips.values()):
            return []   # The tips were not asked for (the backoff, a stop): nothing is ready, report.held says why.
    if any(oid and oid not in present for oid in tips.values()):
        raise RuntimeError('publication refs changed during fetch')
    if git(repo, 'rev-parse', 'HEAD', '--symbolic-full-name', 'HEAD').splitlines() != [tips[MAIN], 'HEAD']:
        # SIGKILL of the Git parent can leave its index locked. Give the whole
        # process group SIGTERM and time to release locks before escalating.
        command = ['git', '-C', str(repo), 'switch', '--quiet', '--detach', tips[MAIN]]
        result = subprocess.run(['timeout', '-k', '10', str(SWITCH_SECONDS), *command])
        if result.returncode in (124, 137, -9):
            raise subprocess.TimeoutExpired(command, SWITCH_SECONDS)
        result.check_returncode()
    return [row for row in candidates if row['head'] in present and row['checked_base'] in present]


def return_to_review(root, rows, reason=None):
    if not rows:
        return
    for row in rows:
        # live: the merger's dispatcher may be rewriting review-rows/<key> right now (a same-review file is kept, see
        # writer_admission.restore_request)
        restore_request(root, row, live=True)
    ids = ','.join(str(int(row['id'])) for row in rows)
    if store(f'SET synchronous_commit = on;\nSELECT merger_handoff.return_to_review(ARRAY[{ids}]::bigint[]);') != 't':
        raise RuntimeError('writer still owns these reviews')
    print(f'{datetime.now(timezone.utc):%H:%M:%S} durable writer: returned {len(rows)} checked reviews'
          + (f' ({reason})' if reason else ''), flush=True)


def scan_candidates(rows, width, blockers, deferred, presence=None, trace=None):
    seen_paths, eligible = set(), []
    scanned = blocked = 0
    presence = presence or {}
    for row in rows[:scan_limit()]:
        scanned += 1
        if row['path'] in seen_paths:
            continue
        # A younger sibling cannot take the place of a deferred first row.
        seen_paths.add(row['path'])
        retry = Revision(row['pr'], row['head']) in deferred
        blocker = first_writer_blocker(blockers, row['pr'], row['path'], presence)
        if trace is not None:
            before = first_writer_blocker(blockers, row['pr'], row['path'], {}, use_checked_problem=False)
            trace.append(dict(pr=row['pr'], head=row['head'], path=row['path'],
                              result='retry' if retry else 'order' if blocker else 'selected',
                              before=before._asdict() if before else None,
                              after=blocker._asdict() if blocker else None))
        if retry or blocker:
            blocked += 1
            continue
        eligible.append(row)
        if len(eligible) == width:
            return eligible, scanned, blocked, 'full'
    return eligible, scanned, blocked, 'scan-limit' if scanned < len(rows) else 'queue-exhausted'


def writer_spacing(command, *args, timeout):
    # The publisher owns its reservation and holds the main lock during both checks.
    return subprocess.run(['bash', '-c', 'source "$1" && shift && "$@"', '_',
                           Path(__file__).resolve().with_name('merger_spacing.sh'), command, *args],
                          timeout=timeout, env=dict(os.environ, OMA_WRITER_SPACING='1', OMA_WRITER_RECONCILING='1'))


def pacing_ready():
    return writer_spacing('writer_pacing_ready', timeout=5).returncode == 0


def locked_transport(repo, *args):
    writer_spacing('writer_transport', 'timeout', '-k', '3', '35', 'git', '-C', repo, *args,
                   timeout=45).check_returncode()


def give_back_lane_rows(lanes):
    """[batch]/[site] rows (035) still undecided while no sole publisher runs: this writer (the dedicated writer, or the
    ordinary path's) never lands them (writer_admission.waiting holds PR reviews only), so they go back to their lanes
    ('publisher-off'), which plan again and push themselves. Without this, a restart with the sole publisher's control
    off (a deploy, a crash after the switch) left them undecided until a sole publisher ran again: the lanes waited out
    their whole budget, and a row offered in the admission window a previous process left open was never decided.
    Round 13: lanes are the lane rows of the tick's own waiting() snapshot (waiting(lanes)), not a query of their own,
    so with Phase B never used (a 028-only store's rows carry no lane) the switch-off path asks the store nothing more
    than main does; once used and switched off, every undecided lane row is still in that snapshot and goes back."""
    return_lane([row for row in lanes if row.get('lane', 'pr') != 'pr'], 'publisher-off')


class Publisher:
    def __init__(self, root, order_directory, repo, github_repo, deadline, main_lock, read, pacing, transport):
        self.root, self.order_directory, self.repo = root, order_directory, repo
        self.github_repo, self.deadline, self.main_lock = github_repo, deadline, main_lock
        self.read, self.pacing, self.transport = read, pacing, transport
        self.owner = None
        self.possible_owner = None
        self.reconciliation = False
        self.prepared = None
        self.validated_inputs = set()
        self.deferred = {}
        self.last_scan = None
        self.path_presence = {}
        self.last_selection = None

    def tick(self):
        root, repo = self.root, self.repo
        next_push = root / 'writer-next-push'
        config = control(root, self.deadline)
        paused = (root / 'budget_low').exists()
        lanes = []  # The same reads' [batch]/[site] rows (035): given back below with no query of their own.
        rows = waiting(lanes)
        plan = current_plan()
        if (root / 'writer-stop').exists() or (repo.parent / 'fetch-lock-seen').exists():
            config = None
        if config is None or paused or plan:
            next_push.unlink(missing_ok=True)
            admission(root)
            lanes = []
            rows = waiting(lanes)  # Offers may have committed before admission closed.
        if not plan and publisher_control(root, self.deadline) is None:
            give_back_lane_rows(lanes)
        if not (config or rows or plan or self.owner):
            (root / 'writer-has-claims').unlink(missing_ok=True)
            if store('SELECT merger_handoff.cooled_down();') == 't':
                (root / 'writer-block-main').unlink(missing_ok=True)
            return
        tips = remote_tips(repo, require_owner=False)
        if plan:
            # A restart blocks ordinary publication until this attempt is
            # reconciled or fenced. The local clock also covers a lost reply.
            (root / 'writer-block-main').touch()
            with exclusive(self.main_lock) as locked:
                if not locked:
                    return
                if reconcile(repo, plan, tips):
                    self.owner = tips[OWNER]
                    restore_completed(root)
                else:
                    if tips[OWNER] in (plan['owner_before'], plan['owner_after']):
                        if self.owner and self.owner != tips[OWNER]:
                            raise RuntimeError('publisher lost ownership')
                        self.owner = fence(repo, tips)
                        tips = remote_tips(repo)
                        if reconcile(repo, plan, tips):
                            restore_completed(root)
                            self.reconciliation = True
                            return
                    elif self.owner not in (None, tips[OWNER], plan['owner_before']):
                        raise RuntimeError('publisher lost ownership')
                    else:
                        self.owner = tips[OWNER]
                    if store(f"SELECT merger_handoff.release_fenced({literal(self.owner)}, "
                             f"{literal(tips[JOURNAL]) if tips[JOURNAL] else 'NULL'});") != 't':
                        return
                self.reconciliation = True
            return
        if self.possible_owner and tips[OWNER] == self.possible_owner:
            # The commit may have been confirmed even if the reply was lost.
            if store('SELECT merger_handoff.cooled_down();') != 't':
                return
            restore_completed(root)
            self.owner = self.possible_owner
        self.possible_owner = None
        if self.reconciliation and store('SELECT merger_handoff.cooled_down();') != 't':
            return
        self.reconciliation = False
        (root / 'writer-block-main').unlink(missing_ok=True)
        if config is None:
            return_to_review(root, rows)
            (root / 'writer-has-claims').unlink(missing_ok=True)
            self.owner = None
            self.prepared = None
            self.validated_inputs.clear()
            return
        if paused:
            return
        width, until = config
        if self.owner and self.owner != tips[OWNER]:
            raise RuntimeError('publisher lost ownership')
        if self.owner is None:
            self.owner = fence(repo, tips)
            tips[OWNER] = self.owner
        (root / 'writer-has-claims').touch()
        admission(root, until)
        if not rows:
            next_push.unlink(missing_ok=True)
            return
        blockers = writer_blockers(root, self.order_directory, rows)
        now = time.monotonic()
        self.deferred = {member: expires for member, expires in self.deferred.items() if expires > now}
        eligible, _, blocked, _ = scan_candidates(rows, width, blockers, self.deferred, self.path_presence)
        if blocked and len(eligible) < width:
            writer_paths.refresh(self.github_repo, blockers, rows[:SCAN_LIMIT], self.path_presence)
        trace = []
        eligible, scanned, blocked, stop = scan_candidates(rows, width, blockers, self.deferred, self.path_presence, trace)
        if trace != self.last_selection:
            write(root / 'writer-selection.json', json.dumps(dict(at=int(time.time()), rows=trace)) + '\n')
            self.last_selection = trace
        scan = (len(eligible), width, scanned, blocked, stop)
        if scan != self.last_scan:
            print(f'durable writer: selection {len(eligible)}/{width}, scanned={scanned} '
                  f'blocked={blocked}, stop={stop}', flush=True)
            self.last_scan = scan
        key = (tips, [review_inputs(row) for row in eligible])
        if self.prepared and self.prepared[0] == key:
            prepared = self.prepared[1]
        elif eligible:
            fetched = checkout_inputs(repo, tips, eligible, root)
            returned = [row for row in eligible if row not in fetched]
            marks = land_audit_marks(root, fetched)
            audit = (marks, bool(marks) and land_stopped(root, repo, tips[MAIN]))
            with TemporaryDirectory(dir=repo.parent) as directory:
                prepared = prepare(repo, self.github_repo, tips, fetched, self.read, lambda _: True, {},
                                   Path(directory), returned, self.validated_inputs, audit, root) if fetched else None
            return_to_review(root, returned)
            self.prepared = (key, prepared) if prepared else None
            if prepared:
                print(f'durable writer: prepared {len(prepared[1])}/{len(eligible)} selected reviews', flush=True)
        else:
            prepared = None
        if not prepared:
            next_push.unlink(missing_ok=True)
            return
        plan, members = prepared
        # Give a ready group a brief opportunity to claim the next window.
        # A stalled publisher's reservation expires without intervention.
        write(next_push, f'{min(until, int(time.time()) + 16)}\n')
        with exclusive(self.main_lock) as writer, exclusive(root / 'writer-dispatch.lock') as dispatch:
            if (not writer or not dispatch or not self.pacing() or config != control(root, self.deadline)
                    or (root / 'writer-stop').exists()):
                return
            # (the land audit's stop, right before the push, on the main the chain is built on: prepare() already
            # returned its checking server's accepts to review on that main; a stop that cannot be read now means a
            # plan built again)
            if land_audit_marks(root, members) and land_stopped(root, repo, plan['main_before']):
                self.prepared = None
                return
            # A new ordinary admission cannot reserve a path between this
            # snapshot and the transport. Older DB claims are checked by stage().
            blockers = writer_blockers(root, self.order_directory, waiting())
            # (the final reservation of every path, right before the push (tools/path_reserve.sh): not reserved, or no
            # answer, nothing is pushed this turn; the plan is built again later)
            if path_reserve_on(repo, plan['main_before']):
                reserved_out, answered = reserve_paths(members, 'durable-writer')
                if reserved_out or not answered:
                    self.prepared = None
                    print('durable writer: not pushed: ' + ('a path is reserved by the site for a receipt credited at '
                          'acceptance' if answered else 'the final reservation got no answer'), flush=True)
                    return
            deferred = []
            with publication_attempt(root):
                self.prepared = None  # Rebuild if a final exact-head read refused a member.
                self.possible_owner = plan['owner_after']
                if publish(repo, self.github_repo, plan, members, root, self.read,
                           lambda row: writer_turn_clear(blockers, row['pr'], row['path'], self.path_presence),
                           self.transport, deferred):
                    self.owner = plan['owner_after']
                    self.possible_owner = None
                    restore_completed(root)
                    stamp = datetime.now(timezone.utc).strftime('%H:%M:%S')
                    print(f'{stamp} durable writer: {len(members)} merges confirmed at {plan["main_after"]}', flush=True)
            if deferred:
                retry_at = time.monotonic() + 30
                self.deferred.update(dict.fromkeys(deferred, retry_at))
                print(f'durable writer: deferred {len(deferred)} members after final eligibility check', flush=True)
            next_push.unlink(missing_ok=True)


# --- PB3: the sole publisher ------------------------------------------------------------------------------------------
# .github/merger-publisher "use <expiry> [width]" makes this process the only writer to main for the PR lane
# (CLAUDE-PHASEB.md 2.3, PHASEB-RECONCILE.md). Review slots offer their decisions to the durable store and end
# (tools/publisher_offer.sh); git_merge.sh's leader is inert (tools/merger_spacing.sh merger_publisher_use).
# Against the Dec 7 trial it has: its own push clock (no shared lock, no writer-block-main, writer-next-push,
# writer-has-claims or writer-publisher-ready), the merger's push kill (150 s) as push timeout, a start-based gap
# instead of the 90 s DB cool-down, admission in its own thread, a prepare pool between turns with a plan cached by
# (main, review_inputs), one GraphQL read per 32 members, and a chain of up to 60 2-parent merges per push.
# C1e: "use <expiry> <width>" may name a width up to MAX_WIDTH (200; a wider one is use at 200, round 1); without a
# width it stays CHAIN_WIDTH (60). The
# receipt journal still gets 32-member segments (group_receipt.prepare_chain), which every old reader accepts.
PUBLISHER_CONTROL = '.github/merger-publisher'
CHAIN_WIDTH = 60          # The default width (no width on the control line): git_merge.sh's MAXCHAIN.
MAX_WIDTH = 200           # The widest chain this version plans; a wider control line is clamped to it (still use).
ADMISSION_WINDOW = 900    # publisher.admit_until = now() + 15 min ...
ADMISSION_INTERVAL = 60   # ... set at most once a minute (migration 035).
FRONTIER_LIMIT = 1500     # publisher_limits.stage_members (036; 500 under 035 alone: the store's own value caps it)
MIN_GAP = 30              # A malformed or zero push gap never means back-to-back pushes.
PREPARE_TIMEOUT = 600
LEGACY_MEMBERS = 500      # The members of a plan up to CHAIN_WIDTH (035's stage_members): as before C1e.
PUSH_KILL_MAX = 300       # Legacy width ceiling, before mirror-only byte scaling.
TURN_BYTES = 40_000_000   # C1e default per-turn cap on new blob bytes with the mirror off (as at c90ff80).
GUARD_READS = 8           # C1e: GraphQL eligibility reads sent together under the main lock (1: one after another).


def member_cap(width):
    """The frontier and plan size for a control width: as before up to CHAIN_WIDTH, FRONTIER_LIMIT when wider."""
    return FRONTIER_LIMIT if writer_mirror.enabled() else LEGACY_MEMBERS if width <= CHAIN_WIDTH else FRONTIER_LIMIT


def turn_kill(kill, commits, byte_count=None):
    """Width-based push budget, then mirror-only byte scaling (including the width ceiling)."""
    seconds = max(kill, min(PUSH_KILL_MAX, scaled(kill, commits)))
    if writer_mirror.enabled() and byte_count is not None:
        base = writer_mirror.TIMEOUT_BASE_BYTES
        size = max(base, min(byte_count, turn_bytes() or writer_mirror.TURN_BYTES))
        return (seconds * size + base - 1) // base
    return writer_mirror.turn_timeout(seconds)


def staged_pack_bytes(repo, plan):
    """Measure the complete publication pack, including journal/owner, excluding remote before tips."""
    revisions = [plan[name + '_after'] for name in ('main', 'journal', 'owner')]
    revisions += ['^' + plan[name + '_before'] for name in ('main', 'journal', 'owner')
                  if plan[name + '_before']]
    # Keep pack bytes on disk, not in memory. No remote negotiation or lazy fetch.
    with TemporaryFile(dir=Path(repo).parent) as packed:
        subprocess.run(['git', '-C', str(repo), 'pack-objects', '--stdout', '--revs', '--thin',
                        '--delta-base-offset'], input=('\n'.join(revisions) + '\n').encode(), stdout=packed,
                       stderr=subprocess.PIPE, check=True, timeout=writer_mirror.turn_timeout(300),
                       env=dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0'))
        return packed.tell()


def _knob(name, default):
    value = os.environ.get(name, '')
    return int(value) if re.fullmatch(r'[0-9]{1,12}', value) else default


def turn_bytes():
    """OMA_PUBLISHER_TURN_BYTES: new blob bytes per turn (0: no cap). Default: writer_mirror.TURN_BYTES (150 MB)
    with the mirror on, where push timeouts scale with turn bytes; TURN_BYTES (40 MB) with it off, as before."""
    return _knob('OMA_PUBLISHER_TURN_BYTES', writer_mirror.TURN_BYTES if writer_mirror.enabled() else TURN_BYTES)


def guard_reads():
    """OMA_PUBLISHER_GUARD_READS: eligibility reads in flight at once (default GUARD_READS; 0 or 1: sequential)."""
    return _knob('OMA_PUBLISHER_GUARD_READS', GUARD_READS)


def blob_sizes(repo, blobs):
    """{blob: size} of the local blobs among these (one cat-file call)."""
    ordered = sorted(blob for blob in blobs if isinstance(blob, str) and OID.fullmatch(blob))
    if not ordered:
        return {}
    records = git(repo, 'cat-file', '--batch-check=%(objectname) %(objecttype) %(objectsize)',
                  data='\n'.join(ordered) + '\n', timeout=scaled(25, len(ordered))).splitlines()
    sizes = {}
    for record in records:
        fields = record.split()
        if len(fields) == 3 and fields[1] == 'blob':
            sizes[fields[0]] = int(fields[2])
    return sizes


def publisher_control(root, deadline):
    """(width, until) while the control says use. Absent, off, shadow, expired or malformed: None (today's path)."""
    if not (root / 'base/tools/merge_by_git').is_file():
        return None
    try:
        raw = (root / 'base' / PUBLISHER_CONTROL).read_bytes()
    except (FileNotFoundError, NotADirectoryError, PermissionError, IsADirectoryError):
        return None
    parsed = publisher_line(raw)
    if parsed is None:
        return None
    width, expiry = parsed
    until = min(expiry, int(deadline))
    return (width, until) if time.time() < until else None


def publisher_line(raw):
    """(width, expiry) of a "use <expiry> [width]" control, or None: the first line read exactly as bash's
    `read -r mode expiry width extra` reads it in tools/merger_spacing.sh merger_publisher_use (C1e: one reading for
    every reader, so no line can be "use" to the publisher and "off" to a slot): up to the first newline, NUL bytes
    dropped, fields split on spaces and tabs only (a CR, a vertical tab or any other byte stays in its field, where
    the field's pattern refuses it), no field after the width. Width without a leading zero; none means 60.
    Round 1, forward compatible: a width over MAX_WIDTH is use at MAX_WIDTH (clamped), never off: off is the ordinary
    writers' path, so a later widening (say 500) read by this version must not start a second writer to main. Only a
    malformed line (a leading zero, 0, junk, an extra field) is off, for every reader alike."""
    first = raw.split(b'\n', 1)[0].replace(b'\0', b'')
    fields = [field for field in re.split(rb'[ \t]+', first) if field]
    if (not 2 <= len(fields) <= 3 or fields[0] != b'use' or not re.fullmatch(rb'[1-9][0-9]{9}', fields[1])
            or len(fields) == 3 and not re.fullmatch(rb'[1-9][0-9]*', fields[2])):
        return None
    width = (MAX_WIDTH if len(fields[2]) > 3 else min(int(fields[2]), MAX_WIDTH)) if len(fields) == 3 else CHAIN_WIDTH
    return width, int(fields[1])


def spacing_values(root):
    """(gap, kill) from merger_spacing.sh: the only things the publisher takes from the shared spacing code."""
    script = Path(__file__).resolve().with_name('merger_spacing.sh')
    result = subprocess.run(['bash', '-c', 'source "$1" && merger_push_gap && merger_push_kill', '_', script],
                            capture_output=True, text=True, timeout=10, check=True,
                            env=dict(os.environ, GITHUB_WORKSPACE=str(root)))
    gap, kill = (int(value) for value in result.stdout.split())
    return max(gap, MIN_GAP), kill


class PushClock:
    """The publisher's own clock. /tmp/oma-last-group-push keeps its one-number shape (the end of the last push, or a
    conservative deadline while one is open) for every other reader; <clock>.publisher adds that push's start, so the
    next turn starts gap seconds after the previous start: the old 90 s cool-down becomes gap minus push time."""

    def __init__(self, path=None):
        self.path = Path(path or os.environ.get('OMA_WRITER_CLOCK') or '/tmp/oma-last-group-push')
        self.start_path = self.path.with_name(self.path.name + '.publisher')
        self.started = None

    def read(self):
        try:
            end = int(self.path.read_text().split()[0])
        except (OSError, ValueError, IndexError):
            return None, None
        try:
            start, recorded = (int(value) for value in self.start_path.read_text().split())
            if recorded != end or start > end:
                start = None
        except (OSError, ValueError):
            start = None
        return start, end

    def due(self, gap):
        start, end = self.read()
        if end is None:
            return 0
        if start is None:
            return end + gap  # Another writer's stamp or a restart: the conservative end-based gap.
        return max(start + gap, end)

    def begin(self, kill):
        # Stamped before transport: a killed publisher leaves a deadline that covers a late push.
        self.started = int(time.time())
        deadline = self.started + kill + 10
        write(self.start_path, f'{self.started} {deadline}\n')
        write(self.path, f'{deadline}\n')

    def end(self, completed):
        if not completed or self.started is None:
            return  # An ambiguous transport keeps the conservative deadline.
        ended = int(time.time())
        write(self.start_path, f'{self.started} {ended}\n')
        write(self.path, f'{ended}\n')


def admission_window(until):
    # The sole publisher's admission turns publisher_limits on (in_use); a close (the drain) turns 028's limits back on.
    call = 'admission(NULL)' if until is None else f'admission(to_timestamp({int(until)}), true)'
    if store(f'SELECT merger_handoff.{call};') != 't':
        raise RuntimeError('could not update durable admission')


class AdmissionHeartbeat:
    """Keeps publisher.admit_until ahead of now from its own thread, so no turn length can close admission (R2)."""

    def __init__(self, interval=ADMISSION_INTERVAL, window=ADMISSION_WINDOW, retry=10, send=None):
        self.interval, self.window, self.retry = interval, window, retry
        self.send = send or admission_window
        self.until = None
        self.beats = 0
        self.failures = 0
        self.lock = threading.Lock()
        self.wake = threading.Event()
        self.stopping = False
        self.thread = None

    def open(self, until):
        with self.lock:
            changed = self.until != until
            self.until = until
        if self.thread is None:
            self.thread = threading.Thread(target=self.run, name='admission', daemon=True)
            self.thread.start()
        elif changed:
            self.wake.set()

    def close(self):
        # Serialized with the thread: no window can be sent after the close.
        with self.lock:
            self.until = None
            self.send(None)

    def stop(self):
        self.stopping = True
        self.wake.set()
        if self.thread is not None:
            self.thread.join(10)

    def run(self):
        while not self.stopping:
            delay = self.interval
            with self.lock:
                until, now = self.until, time.time()
                if until is not None and now < until:
                    try:
                        self.send(min(until, now + self.window))
                        self.beats += 1
                    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError):
                        self.failures += 1
                        delay = self.retry
            self.wake.wait(delay)
            self.wake.clear()


def sparse_patterns(repo):
    try:
        if git(repo, 'config', '--bool', 'core.sparseCheckout') != 'true':
            return None
    except subprocess.CalledProcessError:
        return None
    path = Path(git(repo, 'rev-parse', '--path-format=absolute', '--git-path', 'info/sparse-checkout'))
    return path.read_text().splitlines() if path.is_file() else None


def prepare_worktree(repo, path, main):
    """A private worktree for one pool worker, with the publisher checkout's sparse patterns."""
    if (path / '.git').exists():
        return path
    path.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(['git', '-C', str(repo), 'worktree', 'prune'], capture_output=True, timeout=60,
                   **_prepare_git_options())
    git(repo, 'worktree', 'add', '--quiet', '--detach', '--no-checkout', str(path), main, timeout=60)
    patterns = sparse_patterns(repo)
    if patterns is not None:
        git(path, 'sparse-checkout', 'set', '--no-cone', '--stdin', data='\n'.join(patterns) + '\n', timeout=180)
    sync_worktree(path, main)
    return path


def rebuild_prepare_worktree(repo, path, main):
    """Rebuild once, only while holding this serial slot's claim (including in Git)."""
    for record in git(repo, 'worktree', 'list', '--porcelain', '-z').split('\0\0'):
        fields = record.split('\0')
        if fields[0] != f'worktree {path.resolve()}':
            continue
        if any(field == 'locked' or field.startswith('locked ') for field in fields):
            print(f'durable writer: repairing locked prepare worktree {path}', flush=True)
            git(repo, 'worktree', 'unlock', str(path), timeout=60)
        # prune alone skips locks left by an interrupted worktree add. Remove
        # the exact registration even when its checkout has already vanished.
        # Discard the owned directory first: --force still rejects a partial
        # checkout whose .git link was never written by the interrupted add.
        if path.exists():
            shutil.rmtree(path)
        git(repo, 'worktree', 'remove', '--force', str(path), timeout=60)
        break
    if path.exists():
        shutil.rmtree(path)
    return prepare_worktree(repo, path, main)


def sync_worktree(path, main):
    if git(path, 'rev-parse', 'HEAD') == main and not git(
            path, '--no-optional-locks', 'status', '--porcelain', '--untracked-files=all', '--',
            'tools', 'data', 'content/proposals', 'content/physics/problems', 'proofs', 'statements', 'reductions', timeout=90):
        return
    command = ['git', '-C', str(path), 'reset', '-q', '--hard', main]
    if writer_mirror.enabled():
        # GNU timeout is not installed on stock macOS. Bound the whole Git group.
        with subprocess.Popen(command, start_new_session=True, **_prepare_git_options()) as process:
            try:
                result = process.wait(timeout=SWITCH_SECONDS)
            except subprocess.TimeoutExpired:
                try:
                    if process.poll() is None:
                        os.killpg(process.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass
                process.wait()
                raise
            if result:
                raise subprocess.CalledProcessError(result, command)
    else:
        result = subprocess.run(['timeout', '-k', '10', str(SWITCH_SECONDS), *command])
        if result.returncode in (124, 137, -9):
            raise subprocess.TimeoutExpired('git reset', SWITCH_SECONDS)
        result.check_returncode()
    git(path, 'clean', '-fdq', '--', 'proofs', 'statements', 'reductions', timeout=60)


def check_inputs(repo, main, row, id_cache=None, sync=True):
    """inputs_match in one checkout. True or False is a result for (main, review_inputs); None is unknown."""
    try:
        if sync:
            sync_worktree(repo, main)
        return bool(inputs_match(repo, main, row, id_cache))
    except (OSError, ValueError, subprocess.SubprocessError):
        return None


_WORKTREE = None
_WORKTREE_CLAIM = None
_WORKTREE_PROCESSES = None


@contextmanager
def _prepare_processes(claim):
    """In a spawned pool worker only, keep claims in children and fence shutdown."""
    original, gate, children = subprocess.Popen, threading.Lock(), set()

    class OwnedProcess(original):
        def __init__(self, *args, **kwargs):
            with gate:
                kwargs['pass_fds'] = tuple(set(kwargs.get('pass_fds', ())) | {claim.fileno()})
                kwargs['start_new_session'] = True
                super().__init__(*args, **kwargs)
                children.add(self)

        def kill(self):
            if self.poll() is not None:
                return  # A reaped leader's PID may already belong to another group.
            try:
                os.killpg(self.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass

        def __exit__(self, *args):
            try:
                return super().__exit__(*args)
            finally:
                with gate:
                    children.discard(self)

    subprocess.Popen = OwnedProcess
    try:
        yield gate, children
    finally:
        subprocess.Popen = original


def _pool_watch(owner, processes):
    # Only the publisher owns the write end. EOF also covers SIGKILL before
    # initialization finishes, and close() stopping a stuck check. spawn keeps
    # the write end out of workers; no Linux-only parent-death signal is needed.
    try:
        owner.recv_bytes()
    except (EOFError, OSError):
        pass
    gate, children = processes
    with gate:  # No new child can race shutdown or the claim's release.
        for child in children:
            child.kill()
        for child in children:
            child.wait()
        os._exit(0)  # Only now release the claim, even if the main thread is stuck.


def _pool_init(slots, owner=None):
    global _WORKTREE, _WORKTREE_CLAIM, _WORKTREE_PROCESSES
    for slot in slots:
        claim = open(Path(slot).parent / 'claim.lock', 'a')
        try:
            fcntl.flock(claim, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            claim.close()
            continue
        _WORKTREE, _WORKTREE_CLAIM = Path(slot), claim
        if owner is not None:
            _WORKTREE_PROCESSES = _prepare_processes(claim)
            processes = _WORKTREE_PROCESSES.__enter__()
            threading.Thread(target=_pool_watch, args=(owner, processes), daemon=True).start()
        return
    raise RuntimeError('no free prepare worktree')


def _pool_check(main, row, id_cache):
    return check_inputs(_WORKTREE, main, row, id_cache)


class PreparePool:
    """inputs_match is per file and independent: run it in a process pool, each worker in its own worktree, so one
    candidate's file never sits in another's lint inputs. Mirror serial checks also own a separate worktree."""

    def __init__(self, repo, workers=4, id_cache=None):
        self.repo, self.workers, self.id_cache = Path(repo), int(workers), id_cache
        self.executor = None
        self.recover = writer_mirror.enabled()  # Opt-in; legacy preparation is unchanged.
        self.owner_read = self.owner_write = None
        self.serial_slot = self.serial_claim = None

    def start(self, main):
        base = self.repo.parent / 'prepare-pool'
        slots = [prepare_worktree(self.repo, base / f'w{i}' / 'base', main) for i in range(self.workers)]
        # spawn, not fork: the admission thread may hold locks at fork time.
        context = multiprocessing.get_context('spawn')
        if self.recover:
            self.owner_read, self.owner_write = context.Pipe(duplex=False)
        self.executor = ProcessPoolExecutor(self.workers, mp_context=context, initializer=_pool_init,
                                            initargs=([str(slot) for slot in slots], self.owner_read))

    def serial_fallback(self, main, rows):
        self.close()
        self.workers = 0  # One log line and no retries of claimed/broken slots this run.
        print('durable writer: prepare pool unavailable; checking serially in owned prepare slot', flush=True)
        return self.check(main, rows)

    def serial_check(self, main, rows, id_cache):
        path = self.repo.parent / 'prepare-pool/serial/base'
        previous_claim = getattr(_PREPARE_GIT, 'claim', None)
        try:
            if self.serial_claim is None:
                path.parent.mkdir(parents=True, exist_ok=True)
                # open() keeps this fd non-inheritable, including across heartbeat spawns.
                claim = (path.parent / 'claim.lock').open('a')
                try:
                    fcntl.flock(claim, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except OSError:
                    claim.close()
                    raise
                self.serial_claim = claim
            # Explicitly pass the claim to this thread's Git children: even
            # SIGKILL of the publisher cannot release it during a surviving reset.
            # Never patch Popen here, where the heartbeat also launches children.
            _PREPARE_GIT.claim = self.serial_claim
            if self.serial_slot is None:
                self.serial_slot = rebuild_prepare_worktree(self.repo, path, main)
            results = []
            for row in rows:
                # Let sync failures invalidate the slot instead of being
                # swallowed as an unknown per-row result by check_inputs.
                sync_worktree(self.serial_slot, main)
                results.append(check_inputs(self.serial_slot, main, row, id_cache, sync=False))
            return results
        except (OSError, ValueError, subprocess.SubprocessError):
            if self.serial_claim is not None:
                self.serial_claim.close()
            self.serial_slot = self.serial_claim = None
            return [None] * len(rows)
        finally:
            _PREPARE_GIT.claim = previous_claim

    def check(self, main, rows):
        if not rows:
            return []
        id_cache = str(self.id_cache) if self.id_cache is not None else None
        if self.workers <= 0:
            if self.recover:
                return self.serial_check(main, rows, id_cache)
            return [check_inputs(self.repo, main, row, id_cache, sync=False) for row in rows]
        try:
            if self.executor is None:
                self.start(main)
            futures = [self.executor.submit(_pool_check, main, row, id_cache) for row in rows]
        except (BrokenProcessPool, OSError, RuntimeError, subprocess.SubprocessError):
            if self.recover:
                return self.serial_fallback(main, rows)
            raise
        results = []
        for future in futures:
            try:
                result = future.result(timeout=PREPARE_TIMEOUT)
            except (BrokenProcessPool, FutureTimeout, CancelledError, OSError, RuntimeError):
                if self.recover:
                    # Do not spend PREPARE_TIMEOUT again on every running future.
                    return self.serial_fallback(main, rows)
                # close() cancels the futures still queued: theirs is CancelledError, which is no crash either.
                result = None
                self.close()
            results.append(result)
        if self.recover:
            unknown = [index for index, result in enumerate(results) if result is None]
            if unknown:
                # A row-level fault (including a stranded Git lock) does not
                # discard other results or disable a healthy pool for later turns.
                print(f'durable writer: checking {len(unknown)} unknown prepare rows serially', flush=True)
                retried = self.serial_check(main, [rows[index] for index in unknown], id_cache)
                for index, result in zip(unknown, retried):
                    results[index] = result
        return results

    def close(self):
        try:
            if self.executor is not None:
                self.executor.shutdown(wait=False, cancel_futures=True)
                self.executor = None
        finally:
            # shutdown(wait=False) alone leaves running checks (and their flocks)
            # alive, and interpreter exit still joins them. EOF bounds both waits.
            for owner in (self.owner_write, self.owner_read):
                if owner is not None:
                    owner.close()
            self.owner_read = self.owner_write = None
            if self.serial_claim is not None:
                self.serial_claim.close()
                self.serial_slot = self.serial_claim = None


def valid_pr_row(row):
    fields = row.get('queue_row', '').split('\t') if isinstance(row.get('queue_row'), str) else []
    return (type(row.get('id')) is int and row['id'] > 0 and type(row.get('pr')) is int and 0 < row['pr'] < 10**9
            and all(isinstance(row.get(key), str) and OID.fullmatch(row[key])
                    for key in ('head', 'checked_base', 'policy_tree', 'blob'))
            and isinstance(row.get('path'), str) and PATH.fullmatch(row['path'])
            and row.get('mode') in ('new', 'replace') and (row['mode'] == 'new' or row['path'].startswith('proofs/'))
            and len(fields) in (7, 8) and fields[1] == row['head'] and '\n' not in row['queue_row']
            and '\r' not in row['queue_row'])


def frontier(limit=LEGACY_MEMBERS, lanes=None):
    """The earliest-filed undecided row per path across lanes, by (filing_at, id). PR-lane rows are returned; [batch]
    and [site] rows (PB4) are appended to `lanes` when it is given (else they only hold their paths)."""
    # Per lane (035 frontier_by_lane): a deep backlog of PR rows never keeps [batch] or [site] rows out of view.
    output = store(f'SELECT row_to_json(r) FROM merger_handoff.frontier_by_lane({int(limit)}) r;')
    rows = []
    for line in output.splitlines():
        row = json.loads(line)
        if row.get('lane', 'pr') != 'pr':
            if lanes is not None:
                lanes.append(row)
            continue
        if not valid_pr_row(row):
            raise ValueError('invalid pending review')
        rows.append(row)
    return rows


# --- PB4 lanes through the sole publisher ------------------------------------------------------------------------------
# A [batch] row lands as ONE 2-parent commit (main so far, the pull request's head) with the lane's message verbatim. All
# [site] rows of a turn land as ONE single-parent commit by github-actions[bot]: "[site] N files (claim cX)" or
# "(claims c1 c2 ...)", the body every row's Receipt: lines, then the sorted unique Submitted-by: lines. The PR chain
# goes first, then the [batch] commits, then the [site] commit; same-path order across lanes is the store's (frontier,
# stage). A row whose any file fails at the current main is returned whole (return_lane, "returned <reason>"); the lane
# plans again. A row lands only when it is the earliest undecided filing on every one of its paths (035 eligible()).
# Round 11: a [site] row is ONE receipt file (writer_admission.site_rows: ref_key <claim>:<seq>; the claim is
# landing.claim), so every row has one rank on all of its paths and no two rows ever wait for each other: nothing is
# split. Legacy lanes report to the site and settle their own store credit. With mirror final credit enabled,
# writer_finalize is the sole producer of receipt finalization; it reads this publisher's journal.
BOT = ('-c', 'user.name=github-actions[bot]', '-c', 'user.email=41898282+github-actions[bot]@users.noreply.github.com')
BATCH_SUBJECT = re.compile(r'\[batch\] ([1-9][0-9]*) files? from @\S+ \(#([1-9][0-9]*)\)')
RECEIPT_LINE = re.compile(r'Receipt: ([0-9]+) (\S+) \S+( [0-9a-f]{64})?')
SUBMITTED_LINE = re.compile(r'Submitted-by: [^\n]{1,300}')
# The land audit (tools/land_audit.py): a [site] file the checking server's accept lands with no stock check is named on
# its landing's "Land-audit: leanfast <path> <env commit>" line (tools/site_batch.sh message(), kept per file by
# writer_admission.site_rows). The publisher's [site] commit carries every such line, and never lands such a row while
# main has the stop (land_stopped): it goes back to its lane ("land-audit-stop"), which keeps its place and
# checks it again (plan(): needs_hosted / keep_place under the stop). Which rows those are is the offer's word per file
# (landing.checker, site_fast), not the line's: a row that lost its line is still held, and one with no checker is sent
# back (lane_problem).
LAND_AUDIT_LINE = re.compile(r'Land-audit: leanfast (\S+)(?: ([0-9a-f]{40}))?')
STAGING_TAGS = 'refs/tags/oma-lane/site/'
STAGING_SWEEP = 600       # Seconds between sweeps of stale staging tags, and a never-offered tag's grace.
# Round 9: a tag staged by a lane that died before its offer is named by no row. The sweep reads the tags at least this
# often whatever its gate says (the gate alone missed it once the switch was off and no [site] row was left in the
# store), and such a tag whose claim (c<UTC yyyymmddHHMMSS>..., tools/site_batch.sh CLAIM) started STAGING_ORPHAN
# seconds ago goes at once, even for a publisher that has just started (no first-seen time of its own yet).
# Round 10: both were longer than a publisher job lives, so a process never reached its own idle sweep, and an orphan
# was only deleted by a process started a day after its claim. Now the first sweep of every process reads the tags
# whatever the gate (at its start), then every STAGING_IDLE_SWEEP; STAGING_ORPHAN covers a claim's whole life (batch-pr.yml:
# site_claim 75 min, rented-lane work 150 min, site_land 240 min, site_renew 300 min from the claim) with margin.
# Round 11 (Codex P2): ...but only where staging was ever used: a store that has held a [site] row, the lanes' switch
# seen on (now or by an earlier process: the marker STAGING_MARKER in the dispatcher's root), or lane rows seen by this
# process. Otherwise (PB4 never enabled) the sweep makes no remote call at all, at start or later.
STAGING_MARKER = 'publisher-staging-used'
STAGING_IDLE_SWEEP = 3600
STAGING_ORPHAN = 10 * 3600


def lanes_switch_on(root):
    """.github/publisher-lanes reads "use <expiry>" with expiry in the future (tools/batch_lib.sh publisher_lanes_on),
    in the dispatcher's checkout of main (root/base, where publisher_control reads .github/merger-publisher)."""
    try:
        fields = ((root / 'base/.github/publisher-lanes').read_text().splitlines() or [''])[0].split()
    except (OSError, UnicodeDecodeError):
        return False
    return (len(fields) >= 2 and fields[0] == 'use' and re.fullmatch(r'[0-9]{1,12}', fields[1]) is not None
            and int(fields[1]) > time.time())


def lane_problem(row):
    """None when a batch or site row is well formed; else the reason it goes back to its lane."""
    files, landing = row.get('files'), row.get('landing')
    if (row.get('lane') not in ('batch', 'site') or type(row.get('id')) is not int or row['id'] <= 0
            or not isinstance(row.get('head'), str) or not OID.fullmatch(row['head'])
            or not isinstance(files, list) or not files or not isinstance(landing, dict)
            or not isinstance(landing.get('message'), str) or not isinstance(landing.get('objects_ref'), str)):
        return 'invalid'
    paths = set()
    for item in files:
        if (not isinstance(item, dict) or not isinstance(item.get('path'), str) or not PATH.fullmatch(item['path'])
                or not isinstance(item.get('blob'), str) or not OID.fullmatch(item['blob'])
                or item.get('mode') not in ('new', 'replace')
                or item['mode'] == 'replace' and not item['path'].startswith('proofs/') or item['path'] in paths):
            return 'invalid'
        paths.add(item['path'])
    lines = landing['message'].splitlines()
    if row['lane'] == 'batch':
        subject = BATCH_SUBJECT.fullmatch(lines[0]) if lines else None
        parents = row.get('parents') or []
        if (not subject or subject[2] != row.get('ref_key') or int(subject[1]) != len(files)
                or parents[:1] != [row['head']] or landing['objects_ref'] != f"refs/pull/{row['ref_key']}/head"):
            return 'invalid'
    else:
        receipts = [RECEIPT_LINE.fullmatch(line) for line in lines if line.startswith('Receipt: ')]
        claim = landing.get('claim')
        # (round 11: one receipt file per row, ref_key <claim>:<seq>, and the set's files it was checked with: unit)
        if (not isinstance(claim, str) or not re.fullmatch(r'c[0-9]{1,64}', claim) or len(files) != 1
                or not re.fullmatch(rf'{claim}:[0-9]{{1,18}}', row.get('ref_key', '')) or row.get('parents')
                or not isinstance(landing.get('unit'), dict)
                or landing['unit'].get(files[0]['path']) != files[0]['blob']
                or not all(isinstance(p, str) and PATH.fullmatch(p) and isinstance(b, str) and OID.fullmatch(b)
                           for p, b in landing['unit'].items())
                or not landing['objects_ref'].startswith(f"{STAGING_TAGS}{claim}/")
                or 'rules' in landing and not writer_admission.proof_rules_valid(landing['rules'])
                or not all(receipts) or sorted(m[2] for m in receipts) != sorted(paths)
                or any(line.startswith('Submitted-by: ') and not SUBMITTED_LINE.fullmatch(line) for line in lines)
                or any(line.startswith('Land-audit: ')
                       and not ((m := LAND_AUDIT_LINE.fullmatch(line)) and m[1] in paths) for line in lines)
                or landing.get('checker') in writer_admission.CHECKERS
                and (landing['checker'] == 'leanfast') != bool(land_audit_lines(row))):
            return 'invalid'
        if landing.get('checker') not in writer_admission.CHECKERS:
            # (an offer from before files[].checker (tools/site_batch.sh): a file the checking server's accept lands
            # that lost its "Land-audit:" line would look stock-checked: never taken as stock, sent back to be planned
            # again, and offered again with its checker)
            return 'checker-unknown'
        if writer_mirror.enabled() and os.environ.get('OMA_MIRROR_FINAL_CREDIT') == '1':
            attributed = [writer_finalize.RECEIPT.fullmatch(line) for line in lines
                          if line.startswith('Receipt: ')]
            if (len(attributed) != 1 or attributed[0] is None
                    or attributed[0][1] != row['ref_key'].split(':')[1]):
                return 'receipt-attribution-missing'
    return None


def land_audit_lines(row):
    """A [site] row's "Land-audit:" lines (its file landed on the checking server's accept); none for other rows."""
    if row.get('lane') != 'site':
        return []
    return [line for line in row.get('landing', {}).get('message', '').splitlines() if line.startswith('Land-audit: ')]


def site_fast(row):
    """A [site] row that is not known to be stock-checked (its offer's checker, landing.checker, other than stock): held
    while main has the land audit's stop. lane_problem sends back the rows that carry no checker."""
    return row.get('lane') == 'site' and (row.get('landing') or {}).get('checker') != 'stock'


def proof_rules_problem(repo, main, row, trees=None):
    """None, or the reason a [site] row carrying a proof goes back instead of landing: main's proof admission rules
    (tools/site_batch.sh plan(): tools/lint.py, tools/large_proofs.txt) are no longer the ones the lane checked it under
    (landing.rules, blob ids at its check, '' absent). As plan() does, the file is then checked again under main's
    rules (site_batch.sh keeps its place: "proof-rules-changed <path>"). A row offered without landing.rules (a lane
    from before them) is not checked here. Main's two entries are the same for every row of a turn: with `trees` (the
    turn's TreeCache) they are read once per main, not twice per [site] proof."""
    rules = (row.get('landing') or {}).get('rules')
    proofs = [item['path'] for item in row['files'] if item['path'].startswith('proofs/')]
    if row.get('lane') != 'site' or rules is None or not proofs:
        return None
    for path in writer_admission.PROOF_RULES:
        entry = ls_entry(repo, main, path, trees).split()
        if rules.get(path) != (entry[2] if len(entry) >= 3 else ''):
            return f'proof-rules-changed {proofs[0]}'
    return None


def site_message(rows):
    """The ONE aggregated [site] commit message of a turn."""
    claims = list(dict.fromkeys(row['landing']['claim'] for row in rows))
    count = sum(len(row['files']) for row in rows)
    named = f'claim {claims[0]}' if len(claims) == 1 else 'claims ' + ' '.join(claims)
    receipts, audited, submitted = [], [], set()
    for row in rows:
        for line in row['landing']['message'].splitlines():
            if line.startswith('Receipt: '):
                receipts.append(line)
            elif line.startswith('Land-audit: '):
                audited.append(line)   # (tools/site_batch.sh message()'s order: receipts, these, then the authors)
            elif line.startswith('Submitted-by: '):
                submitted.add(line)
    return (f'[site] {count} files ({named})\n\n'
            + ''.join(f'{line}\n' for line in receipts + audited + sorted(submitted)))


def files_tree(repo, parent, files):
    seconds = scaled(60, len(files)) if writer_mirror.enabled() else 60
    with TemporaryDirectory(dir=repo.parent) as directory:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(directory) / 'index'))
        subprocess.run(['git', '-C', str(repo), 'read-tree', parent], env=env, check=True, timeout=seconds)
        cache = ''.join(f"100644 {item['blob']}\t{item['path']}\n" for item in files)
        subprocess.run(['git', '-C', str(repo), 'update-index', '--add', '--index-info'], input=cache, text=True,
                       env=env, check=True, timeout=seconds)
        return subprocess.check_output(['git', '-C', str(repo), 'write-tree'], env=env, text=True, timeout=seconds).strip()


# The last line of every [batch]/[site] commit this publisher builds (tools/batch_lib.sh PUBLISHED_BY). Since round 8 the
# lanes read it: a landing commit without it is a lane's own push (credited locally, no store call); for one with it
# the lanes ask the decision store's own record (035 publisher_landings: the commit a batch/site row landed in, confirmed
# or staged) whether it is the publisher's. So every landing must carry it (published_by_guard).
PUBLISHED_BY = 'Published-by: oma-sole-publisher'


def landing_message(message):
    """A [batch]/[site] landing's message as committed: the publisher's line last, exactly once."""
    return ''.join(f'{line}\n' for line in message.splitlines() if line != PUBLISHED_BY) + PUBLISHED_BY + '\n'


def published_by_guard(root=None):
    """Round 8: the lanes decide a landing is the publisher's by its Published-by line alone (tools/batch_lib.sh
    publisher_line: a commit without it is a lane's own, credited with no store settle), so a publisher that could land
    a commit without it would strand that commit's store credit. The sole publisher refuses to start unless every
    landing message it builds ends with the line and the lanes' copy of the line (tools/batch_lib.sh PUBLISHED_BY) is
    the same. None when it holds; else why not."""
    samples = ('[batch] 1 files from @a (#1)\n\nbody\n', '[site] 1 files (claim c1)\n\nReceipt: 1 p h\n',
               f'x\n\n{PUBLISHED_BY}\nmore\n', 'x')
    for sample in samples + (site_message([dict(ref_key='c1:1', files=[{}], landing=dict(message=samples[1], claim='c1'))]),):
        built = landing_message(sample).splitlines()
        if built[-1] != PUBLISHED_BY or built.count(PUBLISHED_BY) != 1:
            return 'a landing message without the Published-by line last'
    lib = Path(root or Path(__file__).resolve().parents[1]) / 'tools/batch_lib.sh'
    try:
        text = lib.read_text()
    except OSError:
        return f'{lib} not readable'
    if f'PUBLISHED_BY="{PUBLISHED_BY}"' not in text.splitlines():
        return "the lanes' Published-by line (tools/batch_lib.sh PUBLISHED_BY) differs from the publisher's"
    return None


def lane_commit(repo, parent, files, message, second=None):
    tree = files_tree(repo, parent, files)
    parents = ['-p', parent] + (['-p', second] if second else [])
    message = landing_message(message)
    timeout = 25 if len(files) <= BASE_WIDTH else scaled(25, len(files))  # (C1e: a [site] commit of up to 1,500 files)
    commit = git(repo, *BOT, 'commit-tree', tree, *parents, '-F', '-', data=message, timeout=timeout)
    # Read it back: exactly these files changed, each added (new) or modified (replace), at these blobs.
    raw = git(repo, 'diff-tree', '-r', '--no-renames', '--raw', '--no-abbrev', parent, commit,
              timeout=timeout).splitlines()
    expected = {item['path']: item for item in files}
    if len(raw) != len(expected):
        raise ValueError('lane commit changed other files')
    for line in raw:
        meta, path = line.split('\t', 1)
        old_mode, new_mode, _, blob, status = meta.split()
        item = expected.get(path)
        if (item is None or blob != item['blob'] or new_mode != '100644'
                or status != ('A' if item['mode'] == 'new' else 'M')):
            raise ValueError('lane commit differs from its files')
    return commit


class TreeCache:
    """C1d: the answers of `git ls-tree <commit> -- <path>` (the line it prints, or '' for no entry) for many paths in
    one git call per commit, kept while main stays at one SHA (retain). A commit is immutable, so a cached answer is
    the answer; the lane checks read their entries here instead of one git process per file and prerequisite (1,500
    [site] rows with 2-3 prerequisite levels each was 5-10k processes a turn). OMA_PUBLISHER_TREE_CACHE=0: off."""
    CHUNK = 400          # paths per git call (argument length)
    MAX_ENTRIES = 400000
    FLAT = re.compile(r'[^/]+/[^/]+\.lean')

    def __init__(self, repo):
        self.repo, self.main, self.entries, self.size = Path(repo), None, {}, 0
        self.calls = 0

    def retain(self, main):
        if main != self.main or self.size > self.MAX_ENTRIES:
            self.main, self.entries, self.size = main, {}, 0

    def load(self, commit, paths):
        known = self.entries.setdefault(commit, {})
        todo = sorted({path for path in paths if path not in known})
        # One call answers as one call per path only when no path lies inside another (a directory pathspec beside a
        # deeper one makes ls-tree descend instead of printing the directory): lane paths are <dir>/<file> exactly.
        for path in [path for path in todo if not self.FLAT.fullmatch(path)]:
            self.calls += 1
            known[path] = git(self.repo, 'ls-tree', commit, '--', path)
            self.size += 1
        todo = [path for path in todo if self.FLAT.fullmatch(path)]
        for start in range(0, len(todo), self.CHUNK):
            part = todo[start:start + self.CHUNK]
            self.calls += 1
            raw = subprocess.check_output(['git', '-C', str(self.repo), 'ls-tree', '-z', commit, '--', *part],
                                          timeout=scaled(25, len(part)))
            found = {}
            for record in raw.split(b'\0'):
                if record:
                    meta, _, path = record.decode('utf-8', 'surrogateescape').partition('\t')
                    found[path] = f'{meta}\t{path}'
            for path in part:
                known[path] = found.get(path, '')
            self.size += len(part)

    def entry(self, commit, path):
        known = self.entries.get(commit)
        if known is None or path not in known:
            self.load(commit, [path])
        return self.entries[commit][path]


def tree_cache_enabled():
    return os.environ.get('OMA_PUBLISHER_TREE_CACHE', '1') != '0'


def ls_entry(repo, commit, path, trees=None):
    """`git ls-tree <commit> -- <path>` as git() returns it; from `trees` (a TreeCache) when given."""
    return trees.entry(commit, path) if trees is not None else git(repo, 'ls-tree', commit, '--', path)


def prerequisite_chain(path):
    """Every prerequisite a lane check may read for this file, in order (statement, then its own, ...)."""
    chain = []
    while (pre := prerequisite_of(path)) and pre not in chain:
        chain.append(pre)
        path = pre
    return chain


def file_problem(repo, main, item, trees=None):
    """None when one file of a lane row can land on main as it is now; else the reason (rules of inputs_match)."""
    entry = ls_entry(repo, main, item['path'], trees)
    if item['mode'] == 'new':
        return 'path-on-main' if entry else None
    match = re.fullmatch(r'100(?:644|755) blob ([0-9a-f]{40})\t(.+)', entry)
    if not match or match[2] != item['path']:
        return 'no-incumbent'
    if match[1] == item['blob']:
        return 'path-on-main'
    with TemporaryDirectory(dir=repo.parent) as directory:
        old, new = Path(directory) / 'old.lean', Path(directory) / 'new.lean'
        old.write_bytes(subprocess.check_output(['git', '-C', str(repo), 'cat-file', 'blob', match[1]], timeout=20))
        new.write_bytes(subprocess.check_output(['git', '-C', str(repo), 'cat-file', 'blob', item['blob']], timeout=20))
        lengths = subprocess.check_output([sys.executable, '-I', 'tools/prooflen.py', old, new], cwd=repo, text=True,
                                          timeout=20)
        if lengths.split()[:1] != ['shorter']:
            return 'not-shorter'
        # main's rule (inputs_match, git_merge.sh, group_commits.py): a replacement keeps every "-- Credit:" and
        # "-- Source:" header line of the proof it replaces
        headers = subprocess.run([sys.executable, '-I', 'tools/prooflen.py', '--check-headers', old, new], cwd=repo,
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=20)
    return None if headers.returncode == 0 else 'headers-removed'


def missing_blobs(repo, blobs):
    ordered = sorted(set(blobs))
    if writer_mirror.enabled() and not (Path(repo) / '.git').exists():
        return set(ordered)
    records = git(repo, 'cat-file', '--batch-check=%(objectname) %(objecttype)',
                  data='\n'.join(ordered) + '\n').splitlines()
    return {oid for oid, record in zip(ordered, records, strict=True) if record != f'{oid} blob'}


def lane_objects_missing(repo, row):
    """The row's blobs, and for a [batch] row its head (the commit's second parent), are not all local."""
    return bool(missing_blobs(repo, (item['blob'] for item in row['files']))
                or row['lane'] == 'batch' and not local_commits(repo, {row['head']}))


def site_blobs_from_store(repo, rows):
    """C1f: a [site] row's missing blobs read from the site's object store (R2) instead of its staging tag, only while
    OMA_SITE_BLOB_URL names that store (an https URL with one {blob}; OMA_SITE_BLOB_TOKEN, if set, is sent as a bearer
    token). Each answer is kept only when its bytes hash to the blob id the row names; anything else, and every [batch]
    or PR row (a commit needs its head), goes through the fetch below as before. Mirror mode reads all missing blobs
    in a bounded pool and logs per-row holds; legacy mode keeps its staging-tag fallback. Unset: nothing.
    The number kept."""
    import hashlib
    template = os.environ.get('OMA_SITE_BLOB_URL', '')
    if not template.startswith('https://') or template.count('{blob}') != 1 or any(c in template for c in '\r\n '):
        return 0
    wanted = [row for row in rows if row.get('lane') == 'site']
    try:
        blobs = sorted(blob for blob in missing_blobs(repo, (item['blob'] for row in wanted for item in row['files']))
                       if isinstance(blob, str) and OID.fullmatch(blob)) if wanted else []
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError):
        if writer_mirror.enabled():
            raise writer_mirror.Hold('site blob inventory unavailable; rows held') from None
        return 0   # (round 1) the store is only a shortcut: any doubt leaves every row to the fetch below
    token = os.environ.get('OMA_SITE_BLOB_TOKEN', '')
    if writer_mirror.enabled():
        stopped = threading.Event()
        def hydrate(blob):
            if stopped.is_set():
                return 'rate-stop'
            try:
                data = site_blob_read(template.replace('{blob}', blob), token,
                                      time.monotonic() + SITE_BLOB_READ_SECONDS)
            except writer_mirror.DownloadFailure as error:
                if error.kind == 'rate':
                    stopped.set()  # In-flight reads finish; queued reads must not start after throttling.
                    return 'rate'
                return 'read-unavailable'
            except (OSError, subprocess.SubprocessError):
                return 'read-unavailable'
            if data is None:
                return f'read-unavailable-or-timeout ({SITE_BLOB_READ_SECONDS}s bound)'
            if hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest() != blob:
                return 'hash-mismatch'
            try:
                written = subprocess.run(['git', '-C', str(repo), 'hash-object', '-w', '--no-filters', '--stdin'],
                                         input=data, capture_output=True, timeout=10)
                return None if written.returncode == 0 and written.stdout.strip() == blob.encode() else 'write-failed'
            except (OSError, subprocess.SubprocessError):
                return 'write-failed (10s bound)'
        with ThreadPoolExecutor(max(1, min(32, _knob('OMA_SITE_BLOB_WORKERS', 16)))) as pool:
            failures = {blob: reason for blob, reason in zip(blobs, pool.map(hydrate, blobs), strict=True) if reason}
        for row in wanted:
            failed = [(item['blob'], failures[item['blob']]) for item in row['files'] if item['blob'] in failures]
            if failed:
                # Only ids and our classifications: never URLs, credentials or remote diagnostics.
                blob, reason = failed[0]
                row_id = row.get('id')
                row_id = row_id if isinstance(row_id, int) else 'unknown'
                print(f'{datetime.now(timezone.utc):%H:%M:%S} sole publisher: site row {row_id} holds: '
                      f'{len(failed)} blobs unavailable; {blob}: {reason}', flush=True)
        if stopped.is_set():
            raise writer_mirror.DownloadFailure('rate')
        return len(blobs) - len(failures)
    kept = 0
    deadline = time.monotonic() + SITE_BLOB_SECONDS
    for blob in blobs[:256]:
        if time.monotonic() >= deadline:
            break
        data = site_blob_read(template.replace('{blob}', blob), token,
                              min(deadline, time.monotonic() + SITE_BLOB_READ_SECONDS))
        if data is None or hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest() != blob:
            continue
        try:
            written = subprocess.run(['git', '-C', str(repo), 'hash-object', '-w', '--no-filters', '--stdin'],
                                     input=data, capture_output=True, timeout=10)
            kept += written.returncode == 0 and written.stdout.decode().strip() == blob
        except (OSError, subprocess.SubprocessError):
            continue
    return kept


# Legacy whole-turn budget; both modes bound each individual read. Mirror reads have no batch deadline.
SITE_BLOB_SECONDS = 30
SITE_BLOB_READ_SECONDS = 10


def site_blob_read(url, token, deadline):
    """The body of a 200 answer to GET url, or None: an error, any redirect, an answer over SITE_BLOB_MAX, or one not
    complete by deadline (time.monotonic()).

    Round 2: no redirect is followed (a 3xx is an error), so the bearer token is never sent to another address; the
    row goes to its staging tag. And the deadline covers the whole read, enforced while it runs: before, the timeout
    applied to each socket operation only, so a store that trickled bytes could hold the publisher indefinitely. Now a
    timer shuts the connection's socket down at the deadline, whatever the read is waiting for (connection, TLS,
    headers or body). Round 3: a connection made after the timer fired (slow DNS or connect) is closed at once, the
    connect is given only the time left, and so is every socket operation after it."""
    import http.client
    import socket
    import urllib.request
    left = deadline - time.monotonic()
    if left <= 0:
        return None
    sockets = []
    # Round 3: set by the timer (cut). The timer could fire while the connection was still being made (DNS, connect):
    # there was no socket to shut down yet, and the late connection then ran with no deadline at all. Every step after
    # the connection is made, and every read, checks this flag (and the clock) first.
    expired = threading.Event()
    lock = threading.Lock()

    def over():
        return expired.is_set() or time.monotonic() >= deadline

    class Connection(http.client.HTTPSConnection):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            create = self._create_connection

            def watched(address, timeout=None, source_address=None, *rest):
                # the connect's own timeout is the time left (round 3), not the read's whole budget
                remaining = deadline - time.monotonic()
                if expired.is_set() or remaining <= 0:
                    raise TimeoutError('site blob read: deadline')
                sock = create(address, remaining, source_address, *rest)
                with lock:
                    if over():   # connected late: the timer has already fired, and found nothing to cut
                        sock.close()
                        raise TimeoutError('site blob read: deadline')
                    sock.settimeout(max(0.001, deadline - time.monotonic()))
                    # a second descriptor of the same socket: TLS takes the first over (detach), and shutting this
                    # one down ends every wait on the connection, the handshake's included
                    sockets.append(sock.dup())
                return sock
            self._create_connection = watched

    class Handler(urllib.request.HTTPSHandler):
        def https_open(self, req):
            return self.do_open(Connection, req, context=self._context)

    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, headers, newurl):
            return None   # urllib then raises HTTPError for the 3xx itself

    def cut():
        with lock:
            expired.set()
            for sock in sockets:
                try:
                    sock.shutdown(socket.SHUT_RDWR)
                except OSError:
                    pass
    timer = threading.Timer(left, cut)
    timer.daemon = True
    timer.start()
    request = urllib.request.Request(url, headers={'Authorization': f'Bearer {token}'} if token else {})
    if writer_mirror.enabled():
        request.add_header('User-Agent', writer_mirror.USER_AGENT)
    try:
        with urllib.request.build_opener(Handler, NoRedirect).open(request, timeout=left) as answer:
            if getattr(answer, 'status', None) != 200 or over():
                return None
            data = bytearray()
            while not over():
                chunk = answer.read1(65536)
                if not chunk:   # (a body shorter than its Content-Length was cut: not kept)
                    length = answer.headers.get('Content-Length', '')
                    complete = not length.isdigit() or int(length) == len(data)
                    return bytes(data) if complete and not over() else None
                data += chunk
                if len(data) > SITE_BLOB_MAX:
                    return None
            return None
    except urllib.error.HTTPError as error:
        if writer_mirror.http_rate_limited(error):
            raise writer_mirror.DownloadFailure('rate') from None
        return None
    except (OSError, ValueError, http.client.HTTPException):
        return None
    finally:
        timer.cancel()
        with lock:
            expired.set()
            for sock in sockets:
                sock.close()


SITE_BLOB_MAX = 2_000_000


def fetch_lane_objects(repo, rows, budget=None, outcome=None):
    """Fetch every row's objects_ref (refs/pull/<n>/head, or the [site] staging tag) when its blobs or, for a [batch]
    row, its head commit are missing: blobs cached from another row (the same proof offered twice, a PR row) never mean
    the head is here, and commit-tree needs it. The refs go through fetch_in_chunks, FETCH_LANE_CHUNK a fetch, within
    `budget` (the turn's as lanes see it: FetchBudget.lane(); none: no call limit): its backoff and its stop on HTTP 429
    hold, FETCH_CHUNK_TIMEOUTS transient failures end the fetches, and nothing fans out ref by ref (one missing ref,
    a lane that deleted its tag, is named by Git and the rest is sent again; an error that names none splits the
    chunk). The rows still missing something; `outcome` (a FetchOutcome) gets which refs only wait (not tried, or a
    transient failure) and which Git named as gone."""
    if writer_mirror.enabled():
        writer_mirror.hydrate_packs(repo, rows)
        site_blobs_from_store(repo, rows)
        return [row for row in rows if lane_objects_missing(repo, row)]
    site_blobs_from_store(repo, rows)
    need = [row for row in rows if lane_objects_missing(repo, row)]
    refs = {row['landing']['objects_ref'] for row in need}
    if refs:
        result = fetch_in_chunks(repo, [], refs, FETCH_LANE_CHUNK, budget=budget)
        if outcome is not None:
            outcome.merge(result)
    return [row for row in need if lane_objects_missing(repo, row)]


# --- publication-time checks of [batch] and [site] rows (round 2) ------------------------------------------------------
# A lane checked its files (Lean and lint) on checked_base and planned them there (tools/batch_pr.sh plan_landing,
# tools/site_batch.sh plan: statement flags, prerequisites). The publisher lands them on main as it is at the push, after
# the turn's earlier members, so it checks again what may have changed since: the review flags at main, each file's
# prerequisites on the proposed tree (unchanged since checked_base, or landing in this push before or with it), and,
# when the lint's inputs (tools, data, content/proposals, content/physics/problems) changed since checked_base, the lint itself on the proposed
# tree. [batch] rows also go through the turn's one GraphQL read with the PR rows (open, not draft, into main, at the
# offered head) and the hold list.
REVIEW_FLAGS = ('content/open_review.json', 'content/community_review.json')
LINT_INPUTS = ('tools', 'data', 'content/proposals', 'content/physics/problems')
prerequisite_of = writer_admission.prerequisite_of  # (tools/batch_lib.sh prerequisite_of)


def flagged_ids(repo, main):
    """The statements flagged in review at main (tools/batch_lib.sh flags_of). Unreadable: an error (no lane row lands)."""
    flagged = set()
    for source in REVIEW_FLAGS:
        entry = git(repo, 'ls-tree', main, '--', source)
        if not entry:
            continue
        data = json.loads(git(repo, 'cat-file', 'blob', entry.split()[2], timeout=20))
        value = data.get('flagged') if isinstance(data, dict) else None
        if value is None:
            continue
        if not isinstance(value, dict):
            raise ValueError('flagged is not an object')
        flagged.update(value)
    return flagged


def relint(repo, files, chain, id_cache=None, main=None):
    """lint.py on every file of a lane row, on the proposed tree: main (the checkout) with the row's files and the
    statements and reductions landing before or with it in this push written in place, then restored. True when every
    file passes; else the first failing path (or False when the tree cannot be written)."""
    own = {item['path']: item['blob'] for item in files}
    written = {path: blob for path, blob in chain.items() if not path.startswith('proofs/')}
    written.update(own)
    saved = {}
    try:
        for path, blob in written.items():
            target = repo / path
            if target.is_symlink() or target.parent.is_symlink():
                return False
            saved[path] = target.read_bytes() if target.is_file() else None
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open('wb') as out:
                subprocess.run(['git', '-C', str(repo), 'cat-file', 'blob', blob], stdout=out, check=True, timeout=20)
        cache = ['--id-cache', str(id_cache)] if id_cache is not None else []
        env = lint_env(repo, main)
        for path in own:
            result = subprocess.run([sys.executable, '-I', 'tools/lint.py', path, 'data/catalog.json', *cache],
                                    cwd=repo, capture_output=True, text=True, timeout=30, env=env)
            try:
                lint = json.loads(result.stdout)
            except ValueError:
                return path
            if result.returncode or not isinstance(lint, dict) or lint.get('ok') is not True or lint.get('file') != path:
                return path
        return True
    finally:
        for path, original in saved.items():
            if original is None:
                (repo / path).unlink(missing_ok=True)
            else:
                (repo / path).write_bytes(original)


def lane_unit(row):
    """The rows checked together by one lane run: a [site] claim's rows (one claim's checks saw all of its files; round
    11: each receipt file is a row, landing.claim names the claim), or the row alone ([batch]: the whole pull request is
    one row; a PR row is one file)."""
    return ('site', row['landing']['claim']) if row.get('lane') == 'site' else (row.get('lane', 'pr'), row['id'])


def unit_files(row):
    """Round 11: {path: blob} of the files a [site] row was checked with (its claim's receipt set, landing.unit): a
    prerequisite among them must land with the row or before it, in exactly that version. {} for other lanes (a [batch]
    row carries all of its files itself)."""
    unit = (row.get('landing') or {}).get('unit') if row.get('lane') == 'site' else None
    return unit if isinstance(unit, dict) else {}


def lane_already_proved(repo, main, row, chain, trees=None):
    """Use lint's exact twin/lineage base paths, including a sparse main tree."""
    for item in row['files']:
        path = item['path']
        result = subprocess.run([sys.executable, '-I', 'tools/lint.py', '--base-paths', path],
                                cwd=repo, capture_output=True, text=True, timeout=30, check=True,
                                env={**os.environ, 'GIT_NO_LAZY_FETCH': '1'})
        paths = [p for p in result.stdout.splitlines() if p]
        if not paths:
            continue
        if paths[0] != path or any(not PATH.fullmatch(p) for p in paths):
            raise writer_mirror.Hold('lint base paths unavailable')
        if ls_entry(repo, main, path, trees):
            continue  # Existing files/shorter replacements keep lint's exemption.
        if any(p != path and (p in chain or ls_entry(repo, main, p, trees)) for p in paths[1:]):
            return f'already-proved {path}'
    return None


def lane_inputs_problem(repo, main, row, chain, flagged, id_cache=None, cache=None, units=None, trees=None,
                        proved=None):
    """None when the lane's check of this row still holds on the proposed tree; else the reason it goes back, with the
    file it is about ("<reason> <path>", so the lane can plan again without that one file: round 3).
    chain: {path: blob} of the files landing before or with this row in this push (the PR chain, earlier [batch]
    rows, the other rows of the [site] commit): only rows that are actually in the push (SolePublisher.build checks
    every lane member again on what lands, until nothing more is dropped). units: {path: lane_unit} of who lands each
    path of `chain`. A prerequisite another row supplies counts only when that row is of this row's unit (the same
    claim: the lane checked this file against that very file), or when it supplies the version the check read (as at
    checked_base); any other supplier (a PR row, another batch or claim) is a version the lane never checked against
    (round 4: 9702379 took any supplier). proved: only previously accepted rows for the already-proved check;
    prerequisites still use the full proposed chain, including later rows of the same site claim."""
    own = {item['path'] for item in row['files']}
    unit = unit_files(row)
    base = row['checked_base']
    mine = lane_unit(row)
    for item in row['files']:
        # As the lanes (and the merger): a new proof of a statement flagged in review does not land while it stands.
        if item['mode'] == 'new' and item['path'].startswith('proofs/') and Path(item['path']).stem in flagged:
            return f"flagged {item['path']}"
    used = set()
    for item in row['files']:
        path = item['path']
        while (pre := prerequisite_of(path)) and pre not in used:
            used.add(pre)
            if pre in own:
                break  # It lands with this row.
            if pre in unit:
                # Round 11: a file of the same claim's set, a row of its own: it lands in this push from this claim, or
                # has landed (that very version); else it was returned, and this file goes back too.
                if chain.get(pre) == unit[pre] and (units or {}).get(pre) == mine:
                    break
                if ls_entry(repo, main, pre, trees).split()[2:3] == [unit[pre]]:
                    break
                return f"prerequisite-dropped {item['path']}"
            at_base = ls_entry(repo, base, pre, trees)
            if pre in chain:
                if (units or {}).get(pre) == mine:
                    break  # It lands before or with this row, from a row of the same check (the same claim).
                if at_base.split()[2:3] != [chain[pre]]:
                    return f"prerequisite-changed {item['path']}"  # Another row lands a version the check never read.
                path = pre  # (another row lands the very version the check read: its own prerequisites in turn)
                continue
            at_main = ls_entry(repo, main, pre, trees)
            if at_main != at_base:
                return f"prerequisite-changed {item['path']}"  # Changed, added or removed on main since the check.
            if not at_main:
                break  # No file then or now: a statement of the imported catalogue, which the lint checked.
            path = pre
    if writer_mirror.enabled():
        reason = lane_already_proved(repo, main, row, chain if proved is None else proved, trees)
        if reason:
            return reason
    if base == main or not git(repo, 'diff', '--name-only', base, main, '--', *LINT_INPUTS):
        return None  # The lint's inputs are those the lane's check read.
    key = (main, row['id'], row['head'], json.dumps(row['files'], sort_keys=True),
           tuple(sorted((p, b) for p, b in chain.items() if not p.startswith('proofs/'))))
    if cache is not None and key in cache:
        return cache[key]
    failing = relint(repo, row['files'], chain, id_cache, main)
    reason = None if failing is True else f'lint {failing}' if failing else 'lint'
    if cache is not None:
        cache[key] = reason
    return reason


def landed_tree_problem(repo, main, row, landing, pending, supplied=None, trees=None):
    """The final, independent check of a lane row on the commit it lands in (`landing`: its own merge, holding main, the
    turn's earlier members, its files and, for [site], the other rows of that commit), read from the trees themselves,
    not from what the turn planned: every prerequisite of every file is there either as the lane checked it (as at
    checked_base) or as a member of this push landed it (changed from main), and a prerequisite that is absent is
    absent at checked_base too and is no file of an undecided row that is not in this push (`pending`: a row dropped
    this turn, or one still waiting). A prerequisite this push changes must be landed by the row itself or by a row
    of its unit (`supplied`: {path: blob} of the files of the row and of the rows of its claim in this push, with the
    very blob that lands): another member's version is one the lane never checked against. None, or "<reason> <path>"."""
    base = row['checked_base']
    unit = unit_files(row)
    if supplied is None:
        supplied = {item['path']: item['blob'] for item in row['files']}
    for item in row['files']:
        path, seen = item['path'], set()
        while (pre := prerequisite_of(path)) and pre not in seen:
            seen.add(pre)
            here = ls_entry(repo, landing, pre, trees)
            if pre in unit:
                # Round 11: the same claim's version, landing here or landed before (a row of its own), or nothing.
                if here.split()[2:3] == [unit[pre]]:
                    break
                return f"prerequisite-{'changed' if here else 'dropped'} {item['path']}"
            checked = ls_entry(repo, base, pre, trees)
            if not here:
                if checked:
                    return f"prerequisite-changed {item['path']}"
                if pre in pending:
                    return f"prerequisite-dropped {item['path']}"  # Its statement was to land with a row not in the push.
                break  # A statement of the imported catalogue, as the lane's lint read it.
            if here != checked and here == ls_entry(repo, main, pre, trees):
                return f"prerequisite-changed {item['path']}"  # Changed on main since the check, and not by this push.
            if here != checked and here.split()[2:3] != [supplied.get(pre)]:
                return f"prerequisite-changed {item['path']}"  # Changed by another member of this push, not its unit.
            path = pre
    return None


def one_revision_per_pr(rows):
    """The PR rows with one revision (row) per pull request number, the first in filing order: one head of a pull
    request can be current, so a plan never holds two (the other waits for a later turn)."""
    seen, kept = set(), []
    for row in rows:
        if int(row['pr']) not in seen:
            seen.add(int(row['pr']))
            kept.append(row)
    return kept


def claim_started(ref):
    """When the [site] claim of a staging tag started (its name: refs/tags/oma-lane/site/c<yyyymmddHHMMSS><random>/...),
    in epoch seconds; now when the name carries no such time (no early deletion)."""
    match = re.fullmatch(r'refs/tags/oma-lane/site/c(\d{14})\d*/[0-9a-f]{12}', ref)
    if match:
        try:
            return datetime.strptime(match[1], '%Y%m%d%H%M%S').replace(tzinfo=timezone.utc).timestamp()
        except ValueError:
            pass
    return time.time()


def return_lane(rows, reason):
    if not rows:
        return
    if not writer_admission.RETURNED.fullmatch(f'returned {reason}'):
        # The store refuses a reason it cannot answer (035 return_lane): its first word, else 'invalid', so the row
        # still goes back instead of failing every turn.
        word = reason.split(' ', 1)[0] if isinstance(reason, str) else ''
        reason = word if writer_admission.RETURNED.fullmatch(f'returned {word}') else 'invalid'
    ids = ','.join(str(int(row['id'])) for row in rows)
    if store(f'SET synchronous_commit = on;\nSELECT merger_handoff.return_lane(ARRAY[{ids}]::bigint[], '
             f'{literal(reason)});') != 't':
        raise RuntimeError('writer still owns these lane rows')
    print(f'{datetime.now(timezone.utc):%H:%M:%S} sole publisher: returned {len(rows)} lane rows ({reason})',
          flush=True)


def push_transport(repo, kill):
    def send(*args):
        # Give Git time to release its locks on timeout (as fetch_refs does). The push may still land: reconcile.
        command = ['timeout', '-k', '5', str(kill), 'git', '-C', str(repo), *args]
        if not writer_mirror.enabled():
            subprocess.run(command, check=True, timeout=kill + 20, stdout=subprocess.DEVNULL)
            return
        result = subprocess.run(command, timeout=kill + 20, capture_output=True, text=True)
        if result.returncode in (124, 137, -9):
            raise subprocess.TimeoutExpired(['git', 'push'], kill)
        if result.returncode:
            # Capture, never print transport output (remote URLs can contain credentials).
            raise subprocess.CalledProcessError(result.returncode, ['git', 'push'], result.stdout, result.stderr)
    return send


def definite_reject(error):
    """Only a completed atomic ref rejection, never a timeout/connection failure."""
    if not isinstance(error, subprocess.CalledProcessError) or error.returncode in (124, 137, -9):
        return False
    text = (error.stdout or '') + '\n' + (error.stderr or '')
    if FETCH_NETWORK.search(text) or FETCH_STATUS.search(text) or FETCH_RATE.search(text):
        return False
    return bool(re.search(r'(?m)^!\t[^\n]*:refs/heads/main\t\[rejected\] '
                          r'\((?:stale info|non-fast-forward|fetch first)\)\s*$', text)
                or re.search(r"cannot lock ref 'refs/heads/main': is at [0-9a-f]{40} "
                             r'but expected [0-9a-f]{40}', text))


def release_rejected(repo, plan):
    """A known failed atomic push can be fenced and retired without the unknown-outcome timer.

    Lock the publisher singleton as stage/release_fenced do, and compare every
    attempt field before deletion. A lost reply or changed owner falls back to
    normal recovery. No offered row or credit is changed.
    """
    mirror = writer_mirror.Mirror(repo)
    tips = mirror.sync({}, read_all=True, fetch=False)
    if reconcile(repo, plan, tips, True):
        return True
    if tips[OWNER] != plan['owner_before'] or tips[JOURNAL] != plan['journal_before']:
        return False
    replacement = fence(repo, tips)
    tips = mirror.sync({}, read_all=True, fetch=False)
    if tips[OWNER] != replacement or tips[JOURNAL] != plan['journal_before']:
        return False
    # A foreign main may not be local yet (no second repair in this attempt).
    # Persist our confirmed fence independently so the next turn retains owner.
    mirror.remember({OWNER: replacement})
    fields = ('main_before', 'main_after', 'journal_before', 'journal_after', 'owner_before', 'owner_after')
    match = ' AND '.join(f'a.{name} IS NOT DISTINCT FROM '
                         f'{literal(plan[name]) if plan[name] else "NULL"}' for name in fields)
    store('WITH locked AS MATERIALIZED (SELECT singleton FROM merger_handoff.publisher '
          'WHERE singleton FOR UPDATE), released AS (DELETE FROM merger_handoff.attempt a USING locked l '
          f'WHERE a.singleton = l.singleton AND a.sole AND {match} RETURNING a.singleton) '
          'UPDATE merger_handoff.publisher p SET settled_at = clock_timestamp() FROM released r '
          'WHERE p.singleton = r.singleton RETURNING true;')
    return False  # Not landed; the next turn rebuilds after the configured start-based gap.


def publish_chain(repo, plan, root, transport, gap, kill, clock, gate=None, main_lock=None, final=None,
                  dispatch_lock=None):
    """stage -> push -> reconcile -> confirm, under the runner's main lock (git_merge.sh's lock 8) and only while
    gate() (the control still says use) holds there: at a cut-over a legacy writer that took the lock first pushes
    first, and at a rollback (the control deleted mid-turn) this push never starts once the lock is the publisher's.
    Mirror callers supply the base kill; measure the pack before final() and create transport after staging.
    final(): the last check before the push (the filing order and the eligibility read), under the main lock and
    dispatch_lock (writer-dispatch.lock, which a review takes shared to reserve its file turn)."""
    with exclusive(main_lock) if main_lock is not None else nullcontext(True) as locked, \
            exclusive(dispatch_lock) if dispatch_lock is not None else nullcontext(True) as dispatching:
        if not locked or not dispatching or (gate is not None and not gate()):
            return False
        if writer_mirror.enabled():
            kill = turn_kill(kill, len({member['merge'] for member in plan['members']}),
                             staged_pack_bytes(repo, plan))
            if gate is not None and not gate():
                return False
        if final is not None and (not final() or (gate is not None and not gate())):
            return False  # (the switch read again after the final read: it may have gone off while GitHub answered)
        return _publish_chain(repo, plan, root, transport, gap, kill, clock, gate)


def _publish_chain(repo, plan, root, transport, gap, kill, clock, gate=None):
    before = {MAIN: plan['main_before'], JOURNAL: plan['journal_before'], OWNER: plan['owner_before']}
    after = {MAIN: plan['main_after'], JOURNAL: plan['journal_after'], OWNER: plan['owner_after']}
    if ((root / 'budget_low').exists() or (root / 'writer-stop').exists()
            or not git(repo, 'ls-tree', before[MAIN], '--', 'tools/merge_by_git')):
        return False
    wire = literal(json.dumps(plan, separators=(',', ':')))
    # Round 6: the ordinary writers' barrier (writer-block-main, as the dedicated writer's publication_attempt) is up
    # from before the stage until the attempt is confirmed or released. Only this process's main lock kept them out
    # before (7695359): a publisher killed after its push (or its stage) released that lock with the attempt staged, and
    # with the switch off by then an ordinary writer could push before any recovery reconciled or fenced it. Lifted here
    # only when nothing is staged and the switch is still on (gate); otherwise left up for recover() / drain().
    barrier = root / 'writer-block-main'
    if writer_mirror.enabled():
        until = mirror_barrier(root, pushing=True, kill=kill)
    barrier.touch()
    try:
        # 035: stage refuses within gap seconds of the previous attempt's start (and before its settle).
        if store_members(f'SET synchronous_commit = on;\nSELECT merger_handoff.stage({wire}::jsonb, {int(gap)});',
                         len(plan['members'])) != 't':
            return False
        if writer_mirror.enabled():
            # Staging may be slow: neither transport nor its clock can extend the fixed deadline.
            kill = min(kill, until - int(time.time()) - 30)
            if kill <= 0:
                return False  # Recovery owns the staged attempt; do not start an expired push.
            transport = transport or push_transport(repo, kill)
        clock.begin(kill)
        pushed = False
        rejected = False
        failure = None
        try:
            transport('-c', 'push.negotiate=true', 'push', '--quiet', '--atomic',
                      *(['--porcelain'] if writer_mirror.enabled() else []),
                      *(f'--force-with-lease={ref}:{before[ref] or ""}' for ref in REFS), 'origin',
                      *(f'{after[ref]}:{ref}' for ref in REFS))
            pushed = True
        except subprocess.SubprocessError as error:
            failure = error
            rejected = writer_mirror.enabled() and definite_reject(error)
        finally:
            clock.end(pushed or rejected)
        if writer_mirror.enabled():
            clock.failure = failure
            if rejected:
                return release_rejected(repo, plan)
            if pushed:
                writer_finalize.record_push(repo, after[MAIN])
                writer_mirror.Mirror(repo).remember(after)
        # A completed atomic push updated exactly these refs. Otherwise observe them (the push may have landed).
        observed = dict(after) if pushed else remote_tips(repo)
        if writer_mirror.enabled():
            if not pushed and observed[MAIN] == after[MAIN] and observed[JOURNAL] == after[JOURNAL]:
                # Persist the remote push evidence before store confirmation can
                # retire the attempt. Site rows share this final main commit.
                writer_finalize.record_push(repo, observed[MAIN])
            clock.observed_tips, clock.observed_at = dict(observed), time.time()
        confirmed = reconcile(repo, plan, observed, True)
        if writer_mirror.enabled() and confirmed:
            writer_mirror.Mirror(repo).remember(observed)
        return confirmed
    finally:
        try:
            lift = current_plan() is None and (gate is None or gate())
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError):
            lift = False  # (the store unreadable: counted as staged)
        if lift:
            barrier.unlink(missing_ok=True)
            if writer_mirror.enabled():
                (root / HANDOFF_DEADLINE).unlink(missing_ok=True)


def stale_checkout_lock(repo):
    if writer_mirror.enabled():
        return next(iter(writer_mirror.checkout_locks(repo)), None)
    return next((name for name in ('shallow.lock', 'index.lock') if (repo / '.git' / name).exists()), None)


LEGACY_WRITER_FILES = ('writer-block-main', 'writer-next-push', 'writer-has-claims', 'writer-publisher-ready')


def _finite(value):
    number = float(value)
    if not math.isfinite(number):
        raise ValueError('not a finite number')
    return number


def parse_fetch_waits(text, now):
    """FETCH_WAITS read back: ({wait_key: entry}, backoff or None, not_before, chunk or False when not kept), or None
    when unreadable. Entries with a value that is not a finite number, a deadline in the future or a malformed field are
    dropped one by one; a backoff that is not finite is not kept (none)."""
    try:
        state = json.loads(text)
    except ValueError:
        return None
    if not isinstance(state, dict):
        return None
    rows = {}
    for item in state.get('rows') if isinstance(state.get('rows'), list) else []:
        try:
            key = (int(item['id']), str(item.get('offered_at') or ''))
            entry = dict(pr=int(item['pr']), head=str(item['head']), misses=max(0, int(item['misses'])),
                         **{name: _finite(item[name]) for name in ('first', 'last', 'next')})
        except (KeyError, TypeError, ValueError, AttributeError, OverflowError):
            continue
        if key[0] <= 0 or entry['pr'] <= 0 or not OID.fullmatch(entry['head']) or entry['first'] > now:
            continue
        rows[key] = entry
    backoff = not_before = None
    try:
        backoff, not_before = _finite(state.get('backoff', 0)), _finite(state.get('not_before', 0))
    except (TypeError, ValueError, OverflowError):
        backoff = not_before = None
    if backoff is not None:
        backoff = int(max(0, min(FETCH_BACKOFF_MAX, backoff)))
        not_before = max(0.0, min(not_before, now + FETCH_BACKOFF_MAX * (1 + FETCH_BACKOFF_JITTER)))
    chunk = state.get('chunk', False)
    try:
        chunk = chunk if chunk is None or chunk is False else max(1, min(FETCH_CHUNK, int(chunk)))
    except (TypeError, ValueError, OverflowError):
        chunk = False
    return rows, backoff, not_before, chunk


def parse_backoff_kind(text):
    """The class of the backoff kept in FETCH_WAITS ('backoff_kind'): 'rate' (an HTTP 429) or None (any other)."""
    try:
        state = json.loads(text)
    except (TypeError, ValueError):
        return None
    return 'rate' if isinstance(state, dict) and state.get('backoff_kind') == 'rate' else None


def parse_lane_waits(text, now):
    """The lane rows' waits kept in FETCH_WAITS ('lanes': id, offered_at, first miss): {wait_key: first}. An entry with
    a malformed field, a value that is not a finite number or a first miss in the future is dropped."""
    try:
        state = json.loads(text)
    except ValueError:
        return {}
    items = state.get('lanes') if isinstance(state, dict) else None
    waits = {}
    for item in items if isinstance(items, list) else []:
        try:
            key, first = (int(item['id']), str(item.get('offered_at') or '')), _finite(item['first'])
        except (KeyError, TypeError, ValueError, AttributeError, OverflowError):
            continue
        if key[0] > 0 and first <= now:
            waits[key] = min(first, waits.get(key, first))
    return waits


def read_fetch_waits(path):
    try:
        text = path.read_text()
    except OSError:
        return None
    return parse_fetch_waits(text, time.time())


class SolePublisher:
    mirror = None
    head_index = None
    mirror_turn = False
    STATUS_INTERVAL = 120     # Seconds between "sole publisher: status ..." lines (merger_out.txt, so status.txt).
    started_at = last_status = last_push_at = last_deferral_at = None
    passes = deferrals = fetch_timeouts = fetch_refs_skipped = fetch_rows_returned = 0
    last_deferral = None
    gap = MIN_GAP             # The last push gap (step()): a row waiting for GitHub is deferred at least one gap.
    fetch_chunk = None        # Refs per fetch below FETCH_CHUNK: halved after a chunk timed out, doubled back after a
                              # pass that fetched cleanly (None: FETCH_CHUNK).
    fetch_backoff = 0         # Seconds of the publisher-wide backoff after transient fetch failures (0: none).
    fetch_not_before = 0.0    # Wall time before which no candidate ref is fetched (the backoff).
    fetch_backoff_kind = None # 'rate' while the backoff follows an HTTP 429 (never clamped to the merger ceiling).
    fetch_ended = None        # (turn's FetchBudget, backoff, kind) a fetch that came ended this turn (note_fetch).
    fetch_budget = None       # This turn's GitHub fetches (FetchBudget, renewed by turn()).
    waits_read_at = 0.0       # The last store read for waits the frontier does not show (reconcile_waits).

    def __init__(self, root, order_directory, repo, github_repo, deadline, read, *, transport=None, pool=None,
                 heartbeat=None, clock=None, spacing=None, credit=None, main_lock=None):
        self.root, self.order_directory, self.repo = Path(root), Path(order_directory), Path(repo)
        self.github_repo, self.deadline, self.read = github_repo, int(deadline), read
        self.transport = transport
        self.pool = pool if pool is not None else PreparePool(self.repo, 0)
        self.heartbeat = heartbeat or AdmissionHeartbeat()
        self.clock = clock or PushClock()
        self.spacing = spacing or (lambda: spacing_values(self.root))
        self.credit = credit
        self.credit_process = None
        self.owner = None
        self.tips = None          # As observed by the last ls-remote, or as set by this publisher's own push.
        self.inflight = None      # The plan this process staged or is recovering, until it is settled.
        self.frontier_rows = []   # The last selection's frontier (for the ordinary-review check right before push).
        self.checks = {}          # (main, review_inputs) -> bool: the prepared plan's per-file evidence.
        self.audit_marks = {}     # The turn's checking server accepts (land_audit_rows): (pr, head) -> env.
        self.stop_read = (None, False)   # (main, whether it has the land audit's stop): land_stop().
        self.deferred = {}
        self.path_presence = {}
        self.last_scan = None
        self.not_before = 0
        self.rebuilds = 0         # Plans invalidated by another writer moving main.
        self.turns = 0
        self.pushes = []
        self.lanes = []           # [batch]/[site] frontier rows of the last selection (PB4).
        self.lane_merges = 0
        self.lanes_seen = False
        self.staging_seen = {}    # staging tag -> (oid, first seen): a tag never offered goes after STAGING_SWEEP.
        self.staging_swept = 0
        self.staging_idle = 0     # (the last sweep that read the tags: none yet, so the first one is ungated: round 10)
        self.main_lock = main_lock  # None: MAIN_LOCK, read at the push (tests point it at a private file).
        self.lane_checks = {}     # The lint of lane rows on the proposed tree, by (main, row, files, chain).
        self.batch_turn = False   # Width too small for both: whether [batch] rows had the last turn's slot.
        self.admission_closed = False  # Closed by this process since the control went off.
        self.order_late = []      # PR rows the last filing-order check found behind an older ordinary review.
        self.drained = False      # drain() gave everything back with nothing staged (the barrier lifted).
        self.trees = TreeCache(self.repo) if tree_cache_enabled() else None  # C1d: ls-tree answers per main SHA.
        self.byte_waits = 0       # C1e: rows that waited for a later turn under the per-turn byte cap (turn_bytes).
        self.cap_waits = {}       # C1e round 1: {lane: turns in a row a unit of it waited for the cap} (goes first).
        # wait_key -> {pr, head, first, last, misses, next} (wall times) of a row waiting for GitHub: its first miss starts
        # its FETCH_DEFER_LIMIT deadline, kept on disk (FETCH_WAITS) with the backoff, so neither later misses, pauses
        # nor restarts renew it. Cleared only once its inputs are here or its return to review is confirmed.
        self.fetch_waits = {}
        self.dropped_waits = {}   # wait_key -> wall time this process ended it: a save never takes it back from disk.
        self.waits_read_at = 0.0  # The last store read for waits the frontier does not show (reconcile_waits).
        # wait_key -> first miss of a [batch]/[site] row whose objects or checked base are not here (lane_fetch, and
        # hold_lanes while main cannot be fetched): kept in FETCH_WAITS with the PR rows' waits, so its FETCH_DEFER_LIMIT
        # deadline runs across passes, offline passes and restarts; ended only once its inputs are here, its return is
        # confirmed (return_lanes) or the store no longer has its offer undecided (expire_lane_waits).
        self.lane_waits = {}
        self.dropped_lane_waits = {}   # wait_key -> wall time this process ended it (not taken back from disk).
        self.lane_waits_read_at = 0.0  # The last store read for the lane waits (expire_lane_waits).
        self.load_fetch_waits()
        self.mirror = writer_mirror.Mirror(self.repo) if writer_mirror.enabled() else None
        self.head_index = None
        self.mirror_turn = False
        self.auth_ready = False
        self.recovering = False
        self.pending_finalization = None
        self.mirror_waits_at = 0
        self.mirror_warm_at = 0

    def log(self, message):
        print(f'{datetime.now(timezone.utc):%H:%M:%S} sole publisher: {message}', flush=True)

    def run(self):
        if self.mirror is not None:
            with writer_mirror.owned_checkout(self.repo):
                # Prevent even incidental local object inspection from contacting
                # a promisor remote. All mirror network reads are explicit.
                previous = os.environ.get('GIT_NO_LAZY_FETCH')
                os.environ['GIT_NO_LAZY_FETCH'] = '1'
                try:
                    return self._run()
                finally:
                    if previous is None:
                        os.environ.pop('GIT_NO_LAZY_FETCH', None)
                    else:
                        os.environ['GIT_NO_LAZY_FETCH'] = previous
        return self._run()

    def _run(self):
        # Round 8: never start (no admission opened, nothing staged) unless every landing carries the line the lanes
        # decide ownership by (published_by_guard).
        problem = published_by_guard()
        if problem:
            self.log(f'refusing to start: {problem}')
            self.pool.close()
            raise RuntimeError(f'sole publisher refused to start: {problem}')
        try:
            while time.time() < self.deadline and not (self.root / 'writer-stop').exists():
                self.status_line()
                lock = stale_checkout_lock(self.repo)
                if lock:
                    # Admission stays open (R2). The dispatcher restarts this publisher in a fresh checkout.
                    (self.repo.parent / 'fetch-lock-seen').touch()
                    self.log(f'private Git {lock} persisted between turns; restarting publisher')
                    return
                try:
                    delay = self.step()
                except writer_mirror.Hold as error:
                    self.log(f'held ({error})')
                    self.remote_failed(error)
                    self.deferred_pass(str(error))
                    self.not_before = max(self.not_before, time.time() + 30)
                    delay = 30
                except subprocess.TimeoutExpired as error:
                    verbs = ('switch', 'reset', 'status', 'fetch', 'ls-remote', 'cat-file', 'ls-tree', 'diff', 'push')
                    verb = next((v for v in verbs if isinstance(error.cmd, (list, tuple)) and v in error.cmd),
                                'subprocess')
                    self.log(f'deferred (timeout: {verb} after {error.timeout}s)')
                    self.deferred_pass(f'timeout: {verb} after {error.timeout}s')
                    self.remote_failed(error)
                    if self.mirror is not None:
                        self.not_before = min(self.not_before, time.time() + 120)
                    self.tips, delay = None, 5
                except (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError) as error:
                    self.log(f'deferred ({type(error).__name__})')
                    self.deferred_pass(type(error).__name__)
                    self.remote_failed(error)
                    self.tips, delay = None, 5
                if delay is None:
                    return
                time.sleep(delay)
        finally:
            self.heartbeat.stop()
            self.pool.close()
            self.shutdown_barrier()

    def deferred_pass(self, reason):
        self.deferrals += 1
        self.last_deferral, self.last_deferral_at = reason, time.time()

    def remote_failed(self, error):
        """A pass that ended on a failed GitHub read (ls-remote, fetch) backs off like a failed candidate fetch (unless
        the fetch already did): no ls-remote and no fetch until fetch_not_before, so a GitHub that refuses every read
        is asked about once a backoff (FETCH_BACKOFF_MAX at most), not every 5 s. A fence push that failed and did
        not land (fence(): fence_push) backs off the same way: no ls-remote, fetch or push until fetch_not_before."""
        command = error.cmd if isinstance(getattr(error, 'cmd', None), (list, tuple)) else str(
            getattr(error, 'cmd', '') or '').split()
        pushed = getattr(error, 'fence_push', False)
        download = isinstance(error, writer_mirror.DownloadFailure)
        rate = writer_mirror.rate_limited(getattr(error, 'returncode', 1), getattr(error, 'stdout', None),
                                          getattr(error, 'stderr', None))
        if getattr(error, 'fetch_noted', False) or not (download or rate or {'ls-remote', 'fetch'} & set(command) or pushed):
            return
        kind = error.kind if download else fetch_error(error)
        # (a push that timed out says nothing of the fetch chunk's size: backed off as a transport failure, the chunk
        # left as it is)
        self.note_fetch(['network' if pushed and kind == 'timeout' else kind], 1)
        try:
            self.save_fetch_waits()
        except (OSError, ValueError):
            pass

    def status_line(self, now=None):
        """Every STATUS_INTERVAL seconds one "sole publisher: status ..." line (stdout is merger_out.txt, whose tail is
        merger-state's status.txt), so a publisher that stopped landing says so even when nothing else is logged."""
        now = time.time() if now is None else now
        if self.started_at is None:
            self.started_at = self.last_status = now
            return
        self.passes += 1
        if now - self.last_status < self.STATUS_INTERVAL:
            return
        self.last_status = now
        ago = lambda at: 'never' if at is None else f'{int(now - at)}s ago'  # noqa: E731
        self.log(f'status: up {int(now - self.started_at)}s, passes {self.passes}, turns {self.turns}, '
                 f'merged {sum(merged for merged, _ in self.pushes)}, last push {ago(self.last_push_at)}, '
                 f'deferred {self.deferrals} (last: {self.last_deferral or "none"}, {ago(self.last_deferral_at)}), '
                 f'fetch timeouts {self.fetch_timeouts} (refs not fetched {self.fetch_refs_skipped}, '
                 f'rows returned {self.fetch_rows_returned}), staged {"yes" if self.inflight else "no"}')

    def shutdown_barrier(self):
        """At exit (deadline, writer-stop, a stale checkout lock, an error): a staged attempt still unresolved, or a switch
        that went off before drain() finished, keeps ordinary publication waiting (writer-block-main) for the writer
        that runs next (this publisher restarted, or the dedicated writer, which reconciles and lifts it). An
        unreadable store counts as an attempt staged."""
        try:
            staged = current_plan() is not None
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError):
            staged = True
        if staged or (publisher_control(self.root, self.deadline) is None and not self.drained):
            self.barrier(True)
            self.log('exiting with an attempt staged or the drain unfinished: ordinary publication waits')

    def step(self):
        """One loop pass. A drained mirror idles; the legacy publisher exits."""
        self.clamp_backoff()
        config = publisher_control(self.root, self.deadline)
        if self.mirror is not None and config is None:
            self.tips = None  # Ordinary writers may advance main throughout the handoff.
            if (self.root / HANDOFF_DEADLINE).exists() and time.time() >= mirror_barrier(self.root):
                # Keep the plan/credit evidence until reconciliation or owner
                # fencing, but let ordinary writers resume even if recovery
                # cannot yet reach the store or remote.
                for name in LEGACY_WRITER_FILES:
                    (self.root / name).unlink(missing_ok=True)
                # Expiry releases the barrier, not recovery or the drain below.
        if config is None and (self.mirror is None or self.inflight is not None):
            # The ordinary-writer barrier (writer-block-main, as the dedicated writer's): with the switch off the
            # ordinary writers no longer stand aside (merger_publisher_use is false), so they wait until a staged
            # attempt is reconciled or fenced and every undecided row is given back (drain); drain lifts it.
            self.barrier(True)
        try:
            if config is None and not self.admission_closed:
                # Close admission before recovery, including a previous process's window.
                self.heartbeat.close()
                self.admission_closed = True
            plan = current_plan()
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError):
            if self.mirror is not None and config is None:
                # An unreadable store is not evidence that recovery is empty.
                self.drained = False
                self.barrier(True)
            raise
        if self.mirror is not None:
            if plan and config is None:
                self.drained = False
                self.barrier(True)
            elif config:
                if self.drained:
                    self.tips = None  # Re-enabled after ordinary writers advanced main.
                self.drained = False
        if (self.mirror is not None and config and not plan
                and time.time() - self.mirror_waits_at >= 30):
            # Independent of distributor availability and cadence: object waits
            # still start/expire when a stale manifest prevents every turn.
            self.hold_offline(config[0])
            self.mirror_waits_at = time.time()
            self.retire_packs()
        if (self.mirror is not None and (plan or config) and not (self.repo / '.git').exists()
                and time.time() >= self.fetch_not_before):
            origin = writer_mirror.git(self.root / 'base', 'config', '--get', 'remote.origin.url')
            if config is None:
                self.repo.mkdir(parents=True, exist_ok=True)
                writer_mirror.git(self.repo, 'init', '--quiet')
                writer_mirror.git(self.repo, 'remote', 'add', 'origin', origin)
            else:
                self.mirror.refresh(origin)
        if self.mirror is not None and (plan or config) and not self.auth_ready and (self.repo / '.git').exists():
            writer_mirror.inherit_auth(self.root / 'base', self.repo)
            self.auth_ready = True
        if plan:
            if time.time() < self.fetch_not_before:
                # Under the fetch backoff a staged attempt waits too: no ls-remote, no fence or landed() fetch until
                # fetch_not_before (b981821 recovered every pass, 720 ls-remote calls an hour under HTTP 429). It stays
                # staged (the barrier holds), and is reconciled or fenced once the backoff ends.
                self.inflight, self.tips = plan, None
                return max(1.0, min(10.0, self.fetch_not_before - time.time()))
            self.recover(plan)
            # Settled or released: go on at once. Still staged (a push may land until the release hold): poll the remote
            # every 10 s, not every second.
            return 1 if config and self.inflight is None else 10
        if config is None:
            if self.mirror is not None:
                if not self.drained:
                    self.drain()
                self.warm_mirror()
                # Stay alive after draining: restarting every 30s used to pulse
                # writer-block-main inside ordinary writers' spacing windows.
                return 5
            self.drain()
            return None
        width, until = config
        self.heartbeat.open(until)
        self.admission_closed = False
        if (self.root / 'budget_low').exists():
            return 10
        if self.mirror is not None and time.time() < self.fetch_not_before:
            self.hold_offline(width)
            return max(1.0, min(10.0, self.fetch_not_before - time.time()))
        if self.tips is None:
            # Deadlines first (store and local objects only): a GitHub that keeps failing never keeps a row past its
            # deadline. Under the fetch backoff, not even the ls-remote: the rows' waits are kept (hold_offline).
            if time.time() < self.fetch_not_before:
                self.hold_offline(width)
                return max(1.0, min(10.0, self.fetch_not_before - time.time()))
            try:
                self.expire_fetch_waits([])
                self.expire_lane_waits()
            finally:
                self.save_fetch_waits()
            self.observe(width)
        gap, kill = self.spacing()
        self.gap = gap
        wait = max(self.clock.due(gap), self.not_before) - time.time()
        if wait > 0:
            # Between turns: select, fetch and check in the pool. The next turn then only stages and pushes.
            self.prepare(width)
            self.sweep_staging()
            return max(0.5, min(5, max(self.clock.due(gap), self.not_before) - time.time()))
        self.turn(width, gap, kill)
        if self.mirror is not None and time.time() >= self.fetch_not_before:
            self.remote_succeeded()
        return 1

    def warm_mirror(self):
        """Idle work in the background publisher, under its private checkout lock.

        Only bundle imports: no live-ref sync, auth, publication barrier, SQL or
        receipt/journal work. Existing download, chain and cache bounds apply.
        """
        if time.time() < max(self.mirror_warm_at, self.fetch_not_before, self.not_before):
            return
        try:
            if (self.repo / '.git').exists():
                self.mirror.refresh()
            else:
                origin = writer_mirror.git(self.root / 'base', 'config', '--get', 'remote.origin.url')
                self.mirror.refresh(origin)
            # Importing bundles does not establish that a throttled GitHub recovered.
        except (writer_mirror.Hold, OSError, ValueError, subprocess.SubprocessError) as error:
            self.remote_failed(error)
            self.log('idle mirror refresh deferred')
        finally:
            self.mirror_warm_at = time.time() + 60

    def observe(self, width=None):
        """The tips (ls-remote), and this publisher's fence when it has none. width (step()): a failed ls-remote still
        tries the candidate fetch (tips_or_direct_fetch)."""
        if self.mirror is not None:
            self.mirror.refresh()
            tips = self.mirror.sync(self.mirror.tips(), read_all=True, fetch=False)
            self.remote_succeeded(inputs_pending=True)
            observed_at = time.time()
        else:
            tips = (remote_tips(self.repo, require_owner=False) if width is None
                else self.tips_or_direct_fetch(width, require_owner=False))
        if self.owner is not None and tips[OWNER] != self.owner:
            self.adopt_confirmed(tips)
        if self.owner is None:
            try:
                self.owner = fence(self.repo, tips)
            except subprocess.SubprocessError as error:
                # A refused fence (its fetch, its push, or the ls-remote that confirms it) backs off before it is
                # raised, kept on disk, as recover() does: the next pass, or a restart, waits for fetch_not_before.
                self.remote_failed(error)
                error.fetch_noted = True
                raise
            tips[OWNER] = self.owner
        elif tips[OWNER] != self.owner:
            raise RuntimeError('publisher lost ownership')
        self.tips = tips
        if self.mirror is not None:
            if not all(not oid or writer_mirror.present(self.repo, [oid]) for oid in tips.values()):
                # Observation while waiting never fetches main. The next turn may
                # use its single foreign-write repair.
                self.not_before = min(self.not_before, time.time())
            else:
                self.mirror.remember(tips)
                self.finalize_confirmed(tips, observed_at=observed_at)
        # No staged attempt: the dedicated writer's coordination files have no meaning with one writer.
        for name in LEGACY_WRITER_FILES:
            (self.root / name).unlink(missing_ok=True)
        if self.mirror is not None:
            (self.root / HANDOFF_DEADLINE).unlink(missing_ok=True)

    def adopt_confirmed(self, tips):
        """A lost confirm() reply: the push landed and confirm() committed, but this process never saw the answer. The
        attempt is gone and the owner ref is the plan's owner_after (release_fenced never deletes an attempt whose
        owner_after is on the remote), and main and the journal carry the plan: take the plan's owner and settle it,
        instead of reading the publisher's own push as another writer's forever."""
        plan = self.inflight
        if (plan and tips[OWNER] == plan['owner_after'] and self.owner == plan['owner_before']
                and current_plan() is None and landed(self.repo, plan, tips, True)):  # (deep)
            self.owner = tips[OWNER]
            self.log('confirmation reply was lost; the landing is confirmed on main and the journal')
            self.settled(plan, tips)

    def barrier(self, on):
        """writer-block-main: ordinary publication (git_merge.sh, merger_spacing.sh) waits while it exists and the
        sole publisher's switch is off."""
        if on:
            if self.mirror is not None:
                until = mirror_barrier(self.root)
                if publisher_control(self.root, self.deadline) is None and time.time() >= until:
                    (self.root / 'writer-block-main').unlink(missing_ok=True)
                    return
            (self.root / 'writer-block-main').touch()
        else:
            (self.root / 'writer-block-main').unlink(missing_ok=True)

    def recover(self, plan):
        """A staged attempt from a lost reply or a previous process: reconcile it or fence it (028 semantics), under the
        runner's main lock (as the dedicated writer's recovery): no ordinary push runs between the read of the remote
        and the fence. After mirror handoff expiry, fencing moves only the owner ref:
        ordinary writers keep main, and retirement still requires the store's attempt-age hold."""
        if self.mirror is not None:
            self.inflight, self.tips = plan, None
            # Bundle downloads/maintenance must not hold the shared main lock.
            # A warm checkout can still confirm an exact landing during outage.
            try:
                self.mirror.refresh()
            except writer_mirror.Hold as error:
                if isinstance(error, writer_mirror.DownloadFailure) and error.kind == 'rate':
                    raise  # Do not follow a throttled download with live remote reads.
                self.log('recovery mirror refresh deferred; trying live confirmation')
        with exclusive(self.main_lock or MAIN_LOCK) as locked:
            if not locked:
                self.inflight, self.tips = plan, None
                if self.mirror is not None:
                    self.log('recovery waiting for publication lock; retry in 10s')
                return  # Another writer's push is running: reconciled at the next pass.
            if (self.mirror is not None and publisher_control(self.root, self.deadline) is None
                    and (self.root / HANDOFF_DEADLINE).exists()
                    and time.time() >= mirror_barrier(self.root)):
                self.barrier(False)
            try:
                self.recovering = self.mirror is not None
                self._recover(plan)
            except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as error:
                # A refused ls-remote, fence push or fence/landed() fetch backs off (kept on disk) before it is raised,
                # as observe() and prepare() do: the next pass, or a restart, waits for fetch_not_before before
                # recovering again.
                self.remote_failed(error)
                error.fetch_noted = True
                raise
            finally:
                self.recovering = False
        # Do not hold main's publication lock during the reporting adapter.
        if self.pending_finalization is not None:
            tips, observed_at = self.pending_finalization
            self.pending_finalization = None
            self.finalize_confirmed(tips, observed_at=observed_at)

    def _recover(self, plan):
        repo, root = self.repo, self.root
        self.inflight = plan
        self.tips = None
        # Cached/bootstrap refs cannot supply exact push evidence. Observe
        # and durably record live main before retiring the staged attempt.
        if self.mirror is not None:
            try:
                tips = self.mirror.sync({}, read_all=True, fetch=False)
            except (writer_mirror.Hold, OSError, ValueError, RuntimeError, subprocess.SubprocessError):
                self.log('recovery live refs unavailable; attempt retained')
                raise
            if tips[JOURNAL] and tips[JOURNAL] != plan['journal_before']:
                needed = {tips[ref] for ref, expected in ((MAIN, plan['main_after']), (JOURNAL, plan['journal_after']))
                          if tips[ref] != expected}
                missing = needed - local_commits(repo, needed) if needed else set()
                if missing:
                    # Expected commits may never have been pushed. Repair only
                    # from remote refs; failure uses recover()'s persisted backoff.
                    refs = [MAIN] + ([JOURNAL] if tips[JOURNAL] != plan['journal_after'] else [])
                    fetch_refs(repo, refs, timeout=35)
            # Reset only after the repair too, so repeated fetch 429s double.
            self.remote_succeeded()
        else:
            tips = remote_tips(repo, require_owner=False)
        if reconcile(repo, plan, tips, True):  # (deep: the sole publisher's window)
            self.owner = tips[OWNER]
            self.settled(plan, tips)
            return
        if tips[OWNER] in (plan['owner_before'], plan['owner_after']):
            if (self.mirror is not None and publisher_control(self.root, self.deadline) is None
                    and (root / HANDOFF_DEADLINE).exists() and time.time() >= mirror_barrier(root)):
                self.barrier(False)
            if self.owner and self.owner != tips[OWNER]:
                raise RuntimeError('publisher lost ownership')
            try:
                self.owner = fence(repo, tips)
                observed = remote_tips(repo)
            except (writer_mirror.Hold, OSError, ValueError, RuntimeError, subprocess.SubprocessError):
                if self.mirror is not None:
                    self.log('recovery fence or live refs unavailable; attempt retained')
                raise
            if reconcile(repo, plan, observed, True):
                self.settled(plan, observed)
                return
            if self.mirror is not None:
                tips = observed  # Retirement must use the journal read after fencing.
        elif self.owner not in (None, tips[OWNER], plan['owner_before']):
            raise RuntimeError('publisher lost ownership')
        else:
            self.owner = tips[OWNER]
        if store(f"SELECT merger_handoff.release_fenced({literal(self.owner)}, "
                 f"{literal(tips[JOURNAL]) if tips[JOURNAL] else 'NULL'});") == 't':
            self.inflight = None
            if self.mirror is not None:
                self.barrier(False)
                # Keep the expired deadline through shutdown/store blips until drain() finishes.
                if publisher_control(root, self.deadline) is not None:
                    (root / HANDOFF_DEADLINE).unlink(missing_ok=True)
        elif self.mirror is not None:
            self.log('recovery fence not yet settled; attempt retained, retry in 10s')

    def finalize_confirmed(self, tips, *, observed_at=None):
        """The sole Build C producer; only fresh, confirmed publisher refs.
        Build C's context marker is scoped to this call, never exported to lanes.
        The journal survives confirmation and is the restart recovery source.
        """
        if (self.mirror is None or os.environ.get('OMA_MIRROR_FINAL_CREDIT') != '1'
                or publisher_control(self.root, self.deadline) is None
                or tips.get(OWNER) != self.owner or not tips.get(JOURNAL)):
            return
        observed_at = time.time() if observed_at is None else observed_at
        if self.recovering:
            self.pending_finalization = (dict(tips), observed_at)
            return
        if not all(writer_mirror.present(self.repo, [oid]) for oid in tips.values() if oid):
            return
        writer_finalize.record_push(self.repo, tips[MAIN])
        self.mirror.remember(tips)
        previous = os.environ.get('OMA_MAIN_WRITER')
        os.environ['OMA_MAIN_WRITER'] = 'sole-publisher'
        try:
            result = writer_finalize.reconcile(self.repo, tips[MAIN], tips[JOURNAL], observed_at=observed_at,
                                               checkpoint=self.root / 'publisher-finalized.cursor')
            if result.get('held'):
                self.log('receipt finalization pending; journal retained for independent retries')
        finally:
            if previous is None:
                os.environ.pop('OMA_MAIN_WRITER', None)
            else:
                os.environ['OMA_MAIN_WRITER'] = previous

    def settled(self, plan, observed=None, *, finalize=True, observed_at=None):
        self.inflight = None
        if self.mirror is not None:
            self.barrier(False)
            (self.root / HANDOFF_DEADLINE).unlink(missing_ok=True)
        if self.mirror is not None and finalize and observed is not None:
            # Planned/cached tips are insufficient evidence for Build C's journal.
            self.finalize_confirmed(observed, observed_at=observed_at)
        # Record the publications first (as verdict_one.sh does before a review is done): a proof opened after this
        # landing is then not "filed early" when GitHub reports the prerequisite's merge late.
        try:
            if record_publications(self.root, self.repo, plan) is None:
                self.log('could not record the publications of this landing')
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            self.log(f'could not record the publications of this landing: {error}')
        restore_completed(self.root)
        self.log(f'{len(plan["members"])} merges confirmed at {plan["main_after"]}')
        self.hand_off_credit()

    def drain(self):
        """The control is off: close admission and give every undecided PR-lane row back to ordinary review."""
        self.heartbeat.close()
        undecided = store('SELECT row_to_json(r) FROM merger_handoff.waiting() r;').splitlines()
        lanes = [row for row in map(json.loads, undecided) if row.get('lane', 'pr') != 'pr']
        rows = [row for row in waiting() if row.get('lane', 'pr') == 'pr']
        return_to_review(self.root, rows, 'publisher-off')
        for key in list(self.fetch_waits):
            self.forget_wait(key)   # Every PR row is back: a later offer of the same head starts a new wait.
        self.save_fetch_waits()
        return_lane(lanes, 'publisher-off')  # The lanes plan again; their next offer finds admission closed.
        for key in list(getattr(self, 'lane_waits', {})):
            self.forget_lane_wait(key)
        self.save_fetch_waits()
        if current_plan() is None:
            self.barrier(False)  # Nothing staged, nothing undecided of the publisher's: ordinary publication resumes.
            if self.mirror is not None:
                (self.root / HANDOFF_DEADLINE).unlink(missing_ok=True)
            self.drained = True
        self.log(f'control off: admission closed, {len(rows)} reviews and {len(lanes)} lane rows returned; '
                 'the ordinary path resumes')

    def return_rows(self, rows, reason=None):
        if rows:
            return_to_review(self.root, rows, reason)
            waits = getattr(self, 'fetch_waits', {})
            for row in rows:
                self.checks.pop((self.tips[MAIN] if self.tips else None, review_inputs(row)), None)
                if wait_key(row) in waits:
                    self.forget_wait(wait_key(row))   # (the return is confirmed: the wait ends)

    # --- GitHub fetches: waits, deadlines, backoff, the turn's budget ------------------------------------------------

    def load_fetch_waits(self):
        """The waits, deadlines and backoff a previous process kept (FETCH_WAITS): a restart renews none of them. Any
        value that is not a finite number is dropped (a NaN would hold a deadline or the backoff forever). A wait whose
        row is no longer undecided, or was offered again, is forgotten by reconcile_waits (the store), not by age."""
        try:
            text = (self.root / FETCH_WAITS).read_text()
        except OSError:
            return
        lanes = parse_lane_waits(text, time.time())
        self.lane_waits.update(lanes)
        self._disk_lane_waits = set(lanes)
        state = parse_fetch_waits(text, time.time())
        if state is None:
            return
        rows, backoff, not_before, chunk = state
        self._disk_waits = set(rows)
        clock, now = time.monotonic(), time.time()
        for key, entry in rows.items():
            self.fetch_waits[key] = entry
            if entry['next'] > now:
                self.deferred[Revision(entry['pr'], entry['head'])] = clock + min(entry['next'] - now, FETCH_DEFER_MAX)
        if backoff is not None:
            self.fetch_backoff, self.fetch_not_before = backoff, not_before
            self.fetch_backoff_kind = parse_backoff_kind(text) if backoff else None
        if chunk is not False:
            self.fetch_chunk = chunk

    def forget_wait(self, key):
        """End a wait (its inputs came, its return is confirmed, its offer is gone): a later save does not take it back
        from another process's copy of FETCH_WAITS. Its deferral (self.deferred, by revision) ends with it unless another
        wait holds the same revision (an offer of the same head again), so a row offered again is not left out of
        selection for the old offer's backoff."""
        entry = self.fetch_waits.pop(key, None)
        self.__dict__.setdefault('dropped_waits', {})[key] = time.time()
        if entry is not None:
            member = Revision(entry['pr'], entry['head'])
            if not any(Revision(other['pr'], other['head']) == member for other in self.fetch_waits.values()):
                self.deferred.pop(member, None)

    def save_fetch_waits(self, *, reset_backoff=False):
        """Keep the waits and the backoff (FETCH_WAITS), merged under a lock with what another process on the same root
        kept meanwhile: its waits this process never ended are taken in, a wait it ended since this process last saw the
        file is ended here too, and of a wait both have the earlier deadline (first) is kept; the longer backoff wins.
        Written whole (temp file, rename)."""
        target = self.root / FETCH_WAITS
        lock = self.root / FETCH_WAITS_LOCK
        now = time.time()
        self.dropped_waits = {key: at for key, at in getattr(self, 'dropped_waits', {}).items()
                              if now - at < 4 * FETCH_DEFER_LIMIT}
        self.dropped_lane_waits = {key: at for key, at in getattr(self, 'dropped_lane_waits', {}).items()
                                   if now - at < 4 * FETCH_DEFER_LIMIT}
        if getattr(self, 'lane_waits', None) is None:
            self.lane_waits = {}
        try:
            with lock.open('a') as handle:
                fcntl.flock(handle, fcntl.LOCK_EX)
                try:
                    disk = target.read_text()
                except OSError:
                    disk = None
                state = parse_fetch_waits(disk, now) if disk is not None else None
                if state is not None:
                    rows, backoff, not_before, chunk = state
                    if reset_backoff and writer_mirror.enabled():
                        backoff, not_before = None, 0
                    for key in getattr(self, '_disk_waits', set()) - set(rows):
                        self.fetch_waits.pop(key, None)   # Ended by the other process since this one last saw it.
                    for key, entry in rows.items():
                        mine = self.fetch_waits.get(key)
                        if mine is None:
                            if key not in self.dropped_waits:
                                self.fetch_waits[key] = entry
                        elif mine['head'] == entry['head']:
                            mine.update(first=min(mine['first'], entry['first']),
                                        misses=max(mine['misses'], entry['misses']))
                    # Only a backoff still running: one that ended on disk (100640b took it whenever its end was
                    # later than this process's) would undo a reset after a fetch that succeeded here (note_fetch),
                    # so the next failure would start at its doubled length instead of FETCH_BACKOFF_MIN.
                    # An HTTP 429's class is kept when either side's running backoff has it: another process's longer
                    # backoff of another kind (say a 600 s one from before the merger ran) is clamped to the ceiling
                    # first, as clamp_backoff would, and taken only if it still ends later; this process's 429 cooldown
                    # is never cut to it (publisher-backoff-2 took it with no class, then clamped it to 120 s).
                    mine_rate = (bool(self.fetch_backoff) and self.fetch_not_before > now
                                 and getattr(self, 'fetch_backoff_kind', None) == 'rate')
                    disk_rate = bool(backoff) and not_before > now and parse_backoff_kind(disk) == 'rate'
                    if mine_rate and backoff and not disk_rate:
                        ceiling = backoff_ceiling(self.root)
                        if backoff > ceiling:
                            backoff, not_before = ceiling, min(not_before, not_before - backoff + ceiling)
                    # Either side's later end is kept with the running 429's length and class: a record with no
                    # backoff but a later end (another process's pace after a direct fetch, DIRECT_FETCH_PACE) took
                    # the end and erased a running 600 s 'rate' backoff here, and this process's pace erased the
                    # other's when written (r2 review, Codex).
                    if backoff is not None and not_before > max(self.fetch_not_before, now):
                        if mine_rate:
                            self.fetch_backoff, self.fetch_not_before = max(self.fetch_backoff, backoff), not_before
                        else:
                            self.fetch_backoff, self.fetch_not_before = backoff, not_before
                            self.fetch_backoff_kind = 'rate' if backoff and disk_rate else None
                    elif disk_rate:
                        # (GitHub throttled the other process: no shorter ceiling, its length kept)
                        self.fetch_backoff, self.fetch_backoff_kind = max(self.fetch_backoff, backoff), 'rate'
                self.clamp_backoff()   # (a longer backoff taken from disk ends at the ceiling too, unless an HTTP 429's)
                if disk is not None:
                    # The lane waits merge the same way: ended elsewhere since last seen, taken in unless ended here,
                    # the earlier first miss kept.
                    kept = parse_lane_waits(disk, now)
                    for key in getattr(self, '_disk_lane_waits', set()) - set(kept):
                        self.lane_waits.pop(key, None)
                    for key, first in kept.items():
                        if key in self.lane_waits:
                            self.lane_waits[key] = min(self.lane_waits[key], first)
                        elif key not in self.dropped_lane_waits:
                            self.lane_waits[key] = first
                rows = [dict(entry, id=key[0], offered_at=key[1]) for key, entry in sorted(self.fetch_waits.items())]
                lanes = [dict(id=key[0], offered_at=key[1], first=first) for key, first in sorted(self.lane_waits.items())]
                kind = getattr(self, 'fetch_backoff_kind', None) if self.fetch_backoff else None
                text = json.dumps(dict(rows=rows, lanes=lanes, backoff=self.fetch_backoff, backoff_kind=kind,
                                       not_before=self.fetch_not_before, chunk=self.fetch_chunk), sort_keys=True) + '\n'
                if text == disk:
                    self._disk_waits, self._disk_lane_waits = set(self.fetch_waits), set(parse_lane_waits(text, now))
                    return
                temp = target.with_name(f'.{target.name}.{os.getpid()}.tmp')
                try:
                    temp.write_text(text)
                    temp.replace(target)
                except OSError:
                    try:
                        temp.unlink(missing_ok=True)
                    except OSError:
                        pass
                    raise
                self._disk_waits, self._disk_lane_waits = set(self.fetch_waits), set(parse_lane_waits(text, now))
        except OSError as error:
            self.log(f'could not keep the fetch waits ({type(error).__name__})')

    def chunk(self):
        return FETCH_CHUNK if self.fetch_chunk is None else max(1, min(FETCH_CHUNK, self.fetch_chunk))

    def budget(self):
        """This turn's FetchBudget, under the publisher-wide backoff."""
        if self.fetch_budget is None:
            self.fetch_budget = FetchBudget()
        self.fetch_budget.not_before = self.fetch_not_before
        return self.fetch_budget

    def clamp_backoff(self):
        """A backoff longer than the ceiling now (backoff_ceiling: one that began before the merger ran, or one another
        process kept in FETCH_WAITS) ends at the ceiling counted from its start, not from now (a pass every few seconds
        must not push it back). An HTTP 429's backoff (fetch_backoff_kind 'rate') is never shortened."""
        if getattr(self, 'fetch_backoff_kind', None) == 'rate':
            return
        ceiling = 30 if writer_mirror.enabled() else backoff_ceiling(self.root)
        if self.fetch_backoff > ceiling:
            started = self.fetch_not_before - self.fetch_backoff
            self.fetch_backoff = ceiling
            self.fetch_not_before = min(self.fetch_not_before, started + ceiling)

    def note_fetch(self, failures, sent, tips=0):
        """After fetches: a transient failure backs every candidate fetch off (FETCH_BACKOFF_MIN, at least a gap,
        doubling up to backoff_ceiling: FETCH_BACKOFF_MAX, or FETCH_BACKOFF_MERGER while the merger runs) and a timeout
        halves the chunk; a pass that fetched without one ends both. An HTTP 429 ('rate'), or any failure while its
        backoff runs, keeps the FETCH_BACKOFF_MAX ceiling (GitHub throttles: no shorter ceiling for the merger) and ends
        up to FETCH_BACKOFF_JITTER of the backoff later, drawn at random. A failure later in the turn whose fetch ended
        a backoff (the same FetchBudget: say the tips came, then a lane fetch failed) doubles on from that backoff, not
        from FETCH_BACKOFF_MIN: a turn with a failure is not a recovery. `tips` of the `sent` were the publication tips
        fetched alone: they end a backoff of another kind, never an HTTP 429's (main coming says nothing of the refs
        GitHub throttled, a lane fetch's say); a candidate fetch that comes, or a push that lands, ends that one."""
        if failures:
            ended, self.fetch_ended = getattr(self, 'fetch_ended', None), None
            if ended is not None and ended[0] is self.fetch_budget and not self.fetch_backoff:
                self.fetch_backoff, self.fetch_backoff_kind = ended[1:]
            rate = 'rate' in failures or (self.fetch_backoff and getattr(self, 'fetch_backoff_kind', None) == 'rate')
            longer = max(FETCH_BACKOFF_MIN, 0 if writer_mirror.enabled() else self.gap, 2 * self.fetch_backoff)
            if rate and writer_mirror.enabled():
                # Start at five minutes, then ten: at most seven reads in the
                # first throttled hour, even with zero jitter (six thereafter).
                longer = max(FETCH_BACKOFF_MAX // 2, longer)
            ceiling = 30 if writer_mirror.enabled() else backoff_ceiling(self.root)
            self.fetch_backoff = min(FETCH_BACKOFF_MAX if rate else ceiling, longer)
            self.fetch_backoff_kind = 'rate' if rate else None
            jitter = random.uniform(0, FETCH_BACKOFF_JITTER * self.fetch_backoff) if rate else 0.0
            self.fetch_not_before = time.time() + self.fetch_backoff + jitter
            if 'timeout' in failures:
                self.fetch_chunk = max(1, self.chunk() // 2)
            self.log(f'GitHub fetch {"/".join(sorted(set(failures)))}: no candidate fetch for {self.fetch_backoff}s, '
                     f'chunk {self.chunk()}' + (f', stopped for the turn ({self.fetch_budget.stopped})'
                                                   if self.fetch_budget and self.fetch_budget.stopped else ''))
        elif sent and sent <= tips and self.fetch_backoff and getattr(self, 'fetch_backoff_kind', None) == 'rate':
            pass   # (only the tips came: the 429's backoff stays, for its next failure to double on)
        elif sent:
            if self.fetch_backoff and self.fetch_budget is not None:
                self.fetch_ended = (self.fetch_budget, self.fetch_backoff, getattr(self, 'fetch_backoff_kind', None))
            self.fetch_backoff, self.fetch_backoff_kind = 0, None
            self.fetch_chunk = None if 2 * self.chunk() >= FETCH_CHUNK else 2 * self.chunk()

    def note_published(self):
        """A push GitHub took. A fetch backoff that has run out (fetch_not_before past) is reset with its class, as a
        fetch that came resets it (note_fetch): a turn whose inputs were all here (the review checkouts) sends no fetch,
        so an HTTP 429's FETCH_BACKOFF_MAX and 'rate' class lingered after recovery and the next transient failure
        waited 600 s instead of FETCH_BACKOFF_MIN. A backoff still running is left to run. The reset is kept on disk at
        once (FETCH_WAITS): a restart before the next save took the 600 s 'rate' backoff back (r2 review)."""
        if self.fetch_backoff and time.time() >= self.fetch_not_before:
            self.fetch_backoff, self.fetch_backoff_kind = 0, None
            self.save_fetch_waits()

    def remote_succeeded(self, *, inputs_pending=False):
        """Successful tips alone cannot reset throttling of a later input read in the same pass."""
        if inputs_pending and self.fetch_backoff_kind == 'rate':
            return
        if self.mirror is not None and (self.fetch_backoff or self.fetch_not_before):
            self.fetch_backoff, self.fetch_backoff_kind, self.fetch_not_before = 0, None, 0
            self.fetch_ended = None
            self.save_fetch_waits(reset_backoff=True)

    def reconcile_waits(self, now):
        """{wait_key: row} of the waits whose offer is still undecided. A wait the last selection's frontier shows is
        taken from it while its deadline has not come. The store's waiting() rows are read first (the frontier may be
        minutes old: the row merged since, or offered again) for every wait at its deadline (FETCH_DEFER_LIMIT), every
        legacy wait (kept by 86ddec7, with no offer) and, every FETCH_RECONCILE seconds, every wait the (limited)
        frontier does not show. A wait whose row is no longer undecided there, or was offered again (same id, new
        offered_at), is forgotten; a legacy wait takes the offer of the undecided row of its id and head (keeping its
        first miss), or is forgotten when there is none."""
        offered = {wait_key(row): row for row in self.frontier_rows}
        due = lambda key: now - self.fetch_waits[key]['first'] >= FETCH_DEFER_LIMIT  # noqa: E731
        legacy = [key for key in self.fetch_waits if not key[1]]
        unseen = [key for key in self.fetch_waits if key not in offered]
        if not legacy and not any(due(key) for key in self.fetch_waits) and (
                not unseen or now - self.waits_read_at < FETCH_RECONCILE):
            return offered
        stored = {wait_key(row): row for row in waiting()}
        self.waits_read_at = now
        by_id = {key[0]: row for key, row in stored.items()}
        for key in legacy:
            entry = self.fetch_waits.pop(key)
            self.dropped_waits = getattr(self, 'dropped_waits', {})
            self.dropped_waits[key] = time.time()   # (the legacy key is not taken back from the file)
            row = by_id.get(key[0])
            if row is None or row['head'] != entry['head']:
                self.deferred.pop(Revision(entry['pr'], entry['head']), None)
                continue
            mine = self.fetch_waits.get(wait_key(row))
            if mine is None:
                self.fetch_waits[wait_key(row)] = entry
                self.dropped_waits.pop(wait_key(row), None)
            else:
                mine.update(first=min(mine['first'], entry['first']), misses=max(mine['misses'], entry['misses']))
        for key in [key for key in self.fetch_waits if key not in offered or due(key)]:
            if key in stored:
                offered[key] = stored[key]
            else:
                offered.pop(key, None)
                self.forget_wait(key)
        return offered

    def expire_fetch_waits(self, eligible):
        """Before any fetch, and before any ls-remote of a pass that has no tips: a row whose wait reached
        FETCH_DEFER_LIMIT goes back to review now, deferred or not, in the frontier or not (unless its inputs came
        meanwhile: its wait ends). Waits whose offer is no longer undecided are forgotten (reconcile_waits). The
        eligible rows that remain."""
        now = time.time()
        offered = self.reconcile_waits(now)
        expired = [offered[key] for key, entry in self.fetch_waits.items()
                   if key in offered and now - entry['first'] >= FETCH_DEFER_LIMIT]
        if not expired:
            return eligible
        present = local_commits(self.repo, {row[name] for row in expired for name in ('head', 'checked_base')})
        back = []
        for row in expired:
            if row['head'] in present and row['checked_base'] in present:
                self.forget_wait(wait_key(row))
                self.deferred.pop(Revision(row['pr'], row['head']), None)
            else:
                back.append(row)
        if back:
            self.fetch_rows_returned += len(back)
            self.log(f'{len(back)} rows not fetched within {FETCH_DEFER_LIMIT}s of their first miss: returned to review')
            self.return_rows(back, 'fetch-missing')   # (raises unless the store confirms: their waits stay)
        gone = {row['id'] for row in back}
        return [row for row in eligible if row['id'] not in gone]

    def tips_or_direct_fetch(self, width, **options):
        """remote_tips (the one ls-remote of main, journal and owner). When it fails for a reason in DIRECT_FETCH_KINDS,
        the candidate fetch is still tried (direct_fetch) before the failure is raised; run() then backs off only if
        direct_fetch did not decide it (the failure is marked fetch_noted when it did)."""
        try:
            return remote_tips(self.repo, **options)
        except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as error:
            if self.direct_fetch(width, error):
                error.fetch_noted = True
            raise

    def direct_fetch(self, width, error):
        """The candidate fetch, tried although the ls-remote failed (`error`, of a kind in DIRECT_FETCH_KINDS: a
        timeout, HTTP 5xx, the transport; never after a 429) and outside the backoff, while the merger runs
        (merger_active: its review slots offer the rows) and some selected row's pull head or checked base is not here:
        main by name with those refs (review checkouts first, as checkout_inputs), objects only, within a FetchBudget
        of its own. With no such ref, or no merger, nothing is fetched (False): main alone is never fetched here, so a
        fetch of main that came never ends a backoff (and never asks GitHub every DIRECT_FETCH_PACE seconds for
        nothing). It decides nothing but when GitHub is asked: the tips stay what an ls-remote reads, nothing is
        checked, staged or pushed here, and the rows are settled as a held pass (settle_fetch: a row whose inputs are
        not here waits; one whose ref Git names gone goes back, as does one whose pull ref came with another head: the
        pull request moved since its review). The backoff follows the fetch, before the rows are settled (their
        deferral ends with it): a failure starts it (note_fetch); a fetch that came ends it, and the next ls-remote
        waits DIRECT_FETCH_PACE seconds. A timeout that left shallow.lock backs off and ends the pass: the rows not here
        wait (no miss counted against them), and the run loop restarts the publisher in a fresh checkout. True when it
        so decided the backoff; False (not tried, or the store failed first) leaves the ls-remote's failure to run()
        (remote_failed), as before."""
        if writer_mirror.enabled():
            return False
        kind = fetch_error(error)
        if kind not in DIRECT_FETCH_KINDS or time.time() < self.fetch_not_before or not merger_active(self.root):
            return False
        report = FetchOutcome()
        noted, refs, fetched, eligible, stranded = False, set(), [], [], False
        try:
            eligible = self.expire_fetch_waits(self.select(width, False))
            wanted = {row[name] for row in eligible for name in ('head', 'checked_base')}
            present = local_commits(self.repo, wanted)
            missing = sorted(wanted - present)
            for start in range(0, len(missing), 128):
                try:
                    present |= import_review_objects(self.repo, self.root, set(missing[start:start + 128]))
                except (OSError, RuntimeError, ValueError, subprocess.SubprocessError):
                    pass
            refs = {f"refs/pull/{row['pr']}/head" for row in eligible if row['head'] not in present}
            refs |= {row['checked_base'] for row in eligible if row['checked_base'] not in present}
            if not refs:
                return False
            place = self.fetch_places(eligible)
            place[MAIN] = -1   # (main first: the next turn needs it, and it tells whether GitHub serves fetches)
            try:
                report.merge(fetch_in_chunks(self.repo, [], refs | {MAIN}, self.chunk(), width > CHAIN_WIDTH,
                                             FetchBudget(),
                                             lambda ref: (place.get(ref, len(eligible) * 2), ref_order(ref))))
            except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as failure:
                # (only a timeout that left shallow.lock: the run loop restarts in a fresh checkout)
                report.merge(getattr(failure, 'fetch_outcome', None) or FetchOutcome())
                report.failures.append(fetch_error(failure))
                stranded = (self.repo / '.git/shallow.lock').exists()
            report.held = True
            present = local_commits(self.repo, wanted)
            fetched = [row for row in eligible if row['head'] in present and row['checked_base'] in present]
            for row in eligible:
                if row in fetched:
                    continue
                pull = f"refs/pull/{row['pr']}/head"
                for ref, oid in ((pull, row['head']), (row['checked_base'],) * 2):
                    if oid in present or ref in report.gone:
                        continue
                    if (ref == pull and not stranded and not report.failures and ref in refs
                            and ref not in report.waiting):
                        # The pull ref came, without the reviewed head: the pull request moved (a force push, or
                        # commits pushed since its review). Gone for this row, as checkout_inputs would have it.
                        report.gone.add(ref)
                    else:
                        report.waiting.add(ref)
            report.waiting -= report.gone
            if report.sent:
                self.note_fetch(report.failures, report.sent)
                noted = True
                if not report.failures:
                    self.fetch_not_before = max(self.fetch_not_before, time.time() + DIRECT_FETCH_PACE)
            self.settle_fetch(eligible, fetched, report)
        except (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError) as failure:
            self.log(f'ls-remote {kind}: direct fetch not completed ({type(failure).__name__})')
            return noted
        finally:
            self.save_fetch_waits()
        if stranded:
            self.log(f'ls-remote {kind}: direct fetch left shallow.lock; {len(fetched)} of {len(eligible)} rows have '
                     'their inputs, the others wait')
        elif noted and not report.failures:
            self.log(f'ls-remote {kind}: direct fetch of main and {len(refs)} refs came, {len(fetched)} of '
                     f'{len(eligible)} rows have their inputs; ls-remote again in {DIRECT_FETCH_PACE}s')
        return noted

    def hold_offline(self, width):
        """A pass without tips under the fetch backoff (GitHub refused the last read): no ls-remote, no fetch. The
        selection (the store), the deadlines (expire_fetch_waits), and a wait for every eligible row whose inputs are
        not here, so its deadline runs even when nothing could be asked of GitHub since this process started."""
        try:
            eligible = self.expire_fetch_waits(self.select(width, False))
            self.hold_lanes(self.lanes)   # (the selection's [batch]/[site] rows: waits start, run and end offline too)
            if eligible:
                wanted = {row[name] for row in eligible for name in ('head', 'checked_base')}
                present = local_commits(self.repo, wanted)
                report = FetchOutcome(held=True)
                for row in eligible:
                    if row['head'] not in present:
                        report.waiting.add(f"refs/pull/{row['pr']}/head")
                    if row['checked_base'] not in present:
                        report.waiting.add(row['checked_base'])
                self.settle_fetch(eligible, [], report, quiet=True)
        finally:
            self.save_fetch_waits()

    def select(self, width, refresh):
        lanes = []
        # A PR row of unknown filing time (028-era, filing_known false) is never published by the sole publisher: it is
        # given back to review (drain_unknown_filing) and offered again with its createdAt.
        # (up to CHAIN_WIDTH the call is the base's own; a wider control reads FRONTIER_LIMIT rows a lane)
        read = (frontier(limit=member_cap(width), lanes=lanes) if writer_mirror.enabled()
                else frontier(lanes=lanes) if width <= CHAIN_WIDTH else frontier(limit=member_cap(width), lanes=lanes))
        rows = [row for row in read if row.get('filing_known') is not False]
        self.frontier_rows = rows
        self.lanes = lanes
        self.lanes_seen = self.lanes_seen or bool(lanes)
        blockers = writer_blockers(self.root, self.order_directory, rows)
        now = time.monotonic()
        self.deferred = {member: expires for member, expires in self.deferred.items() if expires > now}
        # A deferral belongs to a wait (settle_fetch, load_fetch_waits): a row offered again (same revision, a new
        # offered_at, so no wait of its own yet) is not deferred for the old offer's misses.
        for row in rows:
            member = Revision(row['pr'], row['head'])
            if member in self.deferred and wait_key(row) not in self.fetch_waits:
                self.deferred.pop(member)
        eligible, _, blocked, _ = scan_candidates(rows, width, blockers, self.deferred, self.path_presence)
        if refresh and blocked and len(eligible) < width:
            # The GraphQL path read for unknown older reviews runs once per turn, not on every pass between turns.
            if self.mirror is not None:
                writer_paths.refresh(self.repo, blockers, rows[:scan_limit()], self.path_presence,
                                     read=writer_paths.local_files)
            else:
                writer_paths.refresh(self.github_repo, blockers, rows[:SCAN_LIMIT], self.path_presence)
        eligible, scanned, blocked, stop = scan_candidates(rows, width, blockers, self.deferred, self.path_presence)
        scan = (len(eligible), width, scanned, blocked, stop)
        if scan != self.last_scan:
            self.log(f'selection {len(eligible)}/{width}, scanned={scanned} blocked={blocked}, stop={stop}')
            self.last_scan = scan
        return eligible

    def prepare(self, width, refresh=False):
        """Rows ready for the next turn at self.tips[MAIN]. Checks are cached by (main, review_inputs): only rows new
        since the last pass are checked, and only a main moved by another writer invalidates the plan. Lane waits at
        their deadline go back first, on every pass (100640b expired them only on a pass without tips: with main moving
        and the candidate fetches refused, a turn held its lane rows (hold_lanes) and kept its tips, and 90 of 120
        lane rows went past their deadline without one going back). They go back before the selection, so a row returned
        here is not in self.lanes for this turn (r5 expired them after it: the turn fetched the returned row, and an
        HTTP 429 on it backed every candidate fetch off)."""
        try:
            if self.mirror is not None:
                self.mirror.check_fresh()
            self.expire_lane_waits()
            eligible = self.select(width, refresh)
            if self.mirror is not None and self.mirror_turn:
                self.mirror_inputs(eligible)
            return self._prepare(width, eligible)
        finally:
            self.save_fetch_waits()

    def retire_packs(self):
        """Complete store snapshot, never the truncated publication frontier."""
        from writer_handoff import MAX_SPOOL_FILES, prune_spool
        try:
            output = store("SELECT DISTINCT landing->>'object_pack' FROM merger_handoff.review "
                           "WHERE disposition IS NULL AND landing->>'object_pack' IS NOT NULL "
                           f"LIMIT {MAX_SPOOL_FILES + 1};")
            protected = output.splitlines()
            if len(protected) <= MAX_SPOOL_FILES:
                prune_spool(protected, complete=True, repo=self.repo)
        except (writer_mirror.Hold, OSError, ValueError, RuntimeError, subprocess.SubprocessError):
            self.log('pack retirement deferred: complete pending set unavailable')

    def mirror_inputs(self, eligible):
        """Local pack handoff, then one bounded fetch by live PR REF (never OID).
        An unavailable ref cannot prevent already-local/site rows from landing.
        Review checkouts are never fetched shallow into this persistent repo.
        """
        self.mirror_turn = False
        lanes = [row for row in self.lanes if lane_problem(row) is None]
        packs = {}
        for row in lanes:
            packs.setdefault(row.get('landing', {}).get('object_pack'), row)
        deadline = time.monotonic() + 45
        for row in list(packs.values())[:64]:
            if time.monotonic() >= deadline:
                break
            try:
                writer_mirror.hydrate_packs(self.repo, [row])
            except (writer_mirror.Hold, OSError, subprocess.SubprocessError) as error:
                if isinstance(error, writer_mirror.DownloadFailure) and error.kind == 'rate':
                    raise  # End the pass; _run persists the publisher-wide backoff.
                pass  # This offer's persisted deadline releases its paths.
        site_blobs_from_store(self.repo, lanes)
        self.hold_lanes(lanes)
        candidates = self.frontier_rows + [r for r in lanes if r.get('lane') == 'batch']
        indexed = {}
        for row in candidates:
            number = int(row['pr'] if row.get('lane', 'pr') == 'pr' else row['ref_key'])
            member = Revision(number, row['head'])
            try:
                if self.head_index is not None and self.head_index.usable(member, self.tips[MAIN]):
                    indexed[number] = member.head
            except writer_mirror.Hold:
                self.head_index = None
                indexed.clear()
                break  # Long hydration aged out the hint; independent site rows proceed.
        local = local_commits(self.repo, set(indexed.values()))
        wanted = {n: oid for n, oid in indexed.items() if oid not in local}
        # Delete only scratch refs, never publication/journal refs. Immutable
        # offers and checked objects are addressed by SHA, not these names.
        refs = writer_mirror.git(self.repo, 'for-each-ref', '--format=%(refname)', 'refs/oma-heads/').splitlines()
        if refs:
            writer_mirror.git(self.repo, 'update-ref', '--stdin',
                              data=''.join(f'delete {ref}\n' for ref in refs).encode())
        if wanted and time.time() >= self.fetch_not_before:
            live = writer_mirror.advertised_heads(self.repo, wanted)
            try:
                fetch_heads = max(1, min(int(os.environ['OMA_PUBLISHER_FETCH_HEADS']), MAX_WIDTH))
            except (KeyError, ValueError):
                fetch_heads = None
            numbers = sorted(wanted)
            # Only an explicit, valid knob opts into filing order. Unset/invalid
            # keeps the legacy numeric order and 64-head cap exactly.
            if fetch_heads is not None:
                selected = [int(row['pr']) for row in eligible if wanted.get(int(row['pr'])) == row['head']]
                numbers = list(dict.fromkeys(selected + numbers))
            numbers = [n for n in numbers if live.get(n) == wanted[n]][:64 if fetch_heads is None else fetch_heads]
            if numbers:
                try:
                    writer_mirror.git(self.repo, 'fetch', '--quiet', '--no-tags', '--no-write-fetch-head',
                                      'origin', *(f'+refs/pull/{n}/head:refs/oma-heads/{n}' for n in numbers),
                                      timeout=120)
                except subprocess.SubprocessError as error:
                    refs = {f'refs/pull/{n}/head' for n in numbers}
                    if fetch_error(error, refs) != 'refused':
                        self.remote_failed(error)
                    # No throw: hydrated lanes and local PRs can still prepare.
                    # The final guard honors fetch_not_before before any push.
                else:
                    self.note_fetch([], 1)
        blockers = writer_blockers(self.root, self.order_directory, self.frontier_rows)
        writer_paths.refresh(self.repo, blockers, self.frontier_rows[:scan_limit()], self.path_presence,
                             read=writer_paths.local_files)
        self.mirror.check_storage()

    def _prepare(self, width, eligible):
        # Waits past their deadline are settled before anything is fetched again.
        eligible = self.expire_fetch_waits(eligible)
        if not eligible:
            return []
        main = self.tips[MAIN]
        # root: heads the review checkouts already hold are copied locally (exact commits, by sha) before GitHub.
        # chunk: GitHub is asked within the turn's budget and the backoff, by row (fetch_places: a row's head and base
        # together, rows that missed before interleaved, then pull refs by number); a transient failure holds back only the rows it could not bring (they wait), the pass goes on.
        place = self.fetch_places(eligible)
        report = FetchOutcome()
        try:
            fetched = checkout_inputs(self.repo, self.tips, eligible, self.root, wide=width > CHAIN_WIDTH,
                                      chunk=self.chunk(), report=report, budget=self.budget(),
                                      order=lambda ref: (place.get(ref, len(eligible) * 2), ref_order(ref)))
        except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as error:
            # The tips alone failed (or a timeout stranded shallow.lock): the pass ends, a transient failure backs off.
            # The rows' waits are recorded first (none could be prepared): their deadlines run while GitHub fails.
            command = error.cmd if isinstance(error.cmd, (list, tuple)) else str(error.cmd).split()
            if 'fetch' in command:
                self.note_fetch(report.failures + [fetch_error(error)], report.sent + 1)
                error.fetch_noted = True
            wanted = {row[name] for row in eligible for name in ('head', 'checked_base')}
            present = local_commits(self.repo, wanted)
            report.held = True
            for row in eligible:
                for ref, oid in ((f"refs/pull/{row['pr']}/head", row['head']), (row['checked_base'],) * 2):
                    if oid not in present and ref not in report.gone:
                        report.waiting.add(ref)
            self.settle_fetch(eligible, [], report)
            raise
        self.note_fetch(report.failures, report.sent, report.tips)
        fetched = self.settle_fetch(eligible, fetched, report)
        self.checks = {key: value for key, value in self.checks.items() if key[0] == main}
        todo = [row for row in fetched if (main, review_inputs(row)) not in self.checks]
        for row, result in zip(todo, self.pool.check(main, todo), strict=True):
            if result is not None:
                self.checks[(main, review_inputs(row))] = result
        self.return_rows([row for row in fetched if self.checks.get((main, review_inputs(row))) is False],
                         'inputs-changed')
        return [row for row in fetched if self.checks.get((main, review_inputs(row))) is True]

    def fetch_places(self, eligible):
        """{ref: place} for the GitHub fetch order of the rows' inputs: by row, a row's pull head and checked base side
        by side (b981821 sorted every pull head before any base, so 150 fresh rows fetched 128 heads and no base: none
        ready); rows that missed before (misses > 0) take one place in every FETCH_RETRY_EVERY, oldest first miss first,
        and the fresh rows the others in rank order, so neither starves the other (b981821 put every missed ref last:
        no retry in 100 busy passes); a ref several rows need (a shared base) takes its earliest row's place."""
        fresh, missed = [], []
        for row in eligible:
            entry = self.fetch_waits.get(wait_key(row))
            if entry and entry['misses']:
                missed.append((entry['first'], len(missed), row))
            else:
                fresh.append(row)
        every = max(2, FETCH_RETRY_EVERY)
        slots = [(index + index // (every - 1), row) for index, row in enumerate(fresh)]
        slots += [(every * index + every - 1, row) for index, (_, _, row) in enumerate(sorted(missed))]
        place = {}
        for slot, row in slots:
            for ref in (f"refs/pull/{row['pr']}/head", row['checked_base']):
                place[ref] = min(place.get(ref, slot), slot)
        return place

    def settle_fetch(self, eligible, fetched, report, quiet=False):
        """After a fetch pass (or none: report.held, the tips not here): a row whose head or checked base Git named as
        gone (a vanished pull ref, a sha GitHub does not serve), or whose pull ref now names another head, goes back
        to review at once. A row GitHub did not send for a transient reason, or not asked for, waits, undecided, until
        its deadline (FETCH_DEFER_LIMIT after its first miss, never renewed). With report.held, a row whose own inputs
        are all here is neither: it is simply not ready (main is not). quiet: no log line or counts unless a row goes
        back (hold_offline, every pass of a backoff). The fetched rows."""
        if writer_mirror.enabled():
            report.held = True
            for row in eligible:
                if row not in fetched:
                    report.waiting.update((f"refs/pull/{row['pr']}/head", row['checked_base']))
        absent = [row for row in eligible if row not in fetched]
        now, clock = time.time(), time.monotonic()
        waits, returned = [], []
        for row in absent:
            member = Revision(row['pr'], row['head'])
            refs = {f"refs/pull/{row['pr']}/head", row['checked_base']}
            if refs & report.gone:
                returned.append(row)
                continue
            if not refs & report.waiting:
                if not report.held:
                    returned.append(row)
                continue
            entry = self.fetch_waits.get(wait_key(row))
            if entry is None:
                entry = self.fetch_waits[wait_key(row)] = dict(pr=row['pr'], head=row['head'], first=now, last=now,
                                                              misses=0, next=now)
                self.__dict__.setdefault('dropped_waits', {}).pop(wait_key(row), None)
            if now - entry['first'] >= FETCH_DEFER_LIMIT:
                returned.append(row)
                continue
            if refs & report.attempted:
                entry['misses'] += 1
            waits.append(row)
            # A row never tried (misses 0: the turn's budget, the backoff, a stop) is not deferred: it keeps its place
            # for the next fetch. A row that missed is deferred until the backoff ends when one runs (no longer: the
            # publisher would wake to skip it), else FETCH_DEFER_SECONDS doubling with its misses (FETCH_DEFER_MAX).
            backoff = max(0.0, min(FETCH_DEFER_MAX, self.fetch_not_before - now))
            defer = (0.0 if not entry['misses'] else backoff if backoff > 0
                     else min(FETCH_DEFER_MAX, FETCH_DEFER_SECONDS << (entry['misses'] - 1)))
            entry.update(last=now, next=now + defer)
            if defer > 0:
                self.deferred[member] = clock + defer
            else:
                self.deferred.pop(member, None)
        for row in fetched:
            if wait_key(row) in self.fetch_waits:
                self.forget_wait(wait_key(row))
        if (report.waiting or report.gone) and (returned or not quiet):
            self.fetch_timeouts += bool(report.failures)
            self.fetch_refs_skipped += len(report.waiting)
            self.fetch_rows_returned += len(returned)
            why = '/'.join(sorted(set(report.failures))) or ('held' if report.held else 'not tried')
            self.log(f'fetch: {len(report.waiting)} refs not fetched ({why}), {len(report.gone)} refused: '
                     f'{len(waits)} of {len(eligible)} rows wait, {len(returned)} returned to review, '
                     f'{len(fetched)} go on')
        self.return_rows(returned, 'fetch-missing')
        return fetched

    def land_audit_rows(self, main, rows):
        """The land audit (tools/land_audit.py) for the turn's PR rows, as the dedicated writer's prepare(): a checking
        server's accept (land_audit_marks: this runner's trusted batch verdict file says so, or a batch row whose file
        is not here) is named on a "Land-audit:" line of its commit (chain()), and while main has the stop it is held:
        returned to review and marked held (land_hold_mark), so the census lists its head for the stock check at once.
        The rows that may land this turn."""
        self.audit_marks = land_audit_marks(self.root, rows)
        if not self.audit_marks or not land_stopped(self.root, self.repo, main):
            return rows
        held = [row for row in rows if (row['pr'], row['head']) in self.audit_marks]
        self.hold_audited(held)
        return [row for row in rows if (row['pr'], row['head']) not in self.audit_marks]

    def land_stop(self, main):
        """land_stopped, read once per main for the lane checks (lane_check runs for every [site] row, in lane_rows and
        again in landed_problems); land_audit_rows and final_check read it themselves."""
        if self.stop_read[0] != main:
            self.stop_read = (main, land_stopped(self.root, self.repo, main))
        return self.stop_read[1]

    def hold_audited(self, rows):
        """Checking server accepts under the land audit's stop: PR rows back to review, marked held; [site] rows back
        to their lane, all in one call ("land-audit-stop": each row is one file; the lane keeps its place and sends it
        to the stock check, needs_hosted on a runner without Lean: tools/site_batch.sh lane_audit_back)."""
        prs = [row for row in rows if row.get('lane', 'pr') == 'pr']
        for row in prs:
            if OID.fullmatch(str(row.get('head'))):
                land_hold_mark(self.root, row)
        self.return_rows(prs, 'land-audit-stop')
        return_lane([row for row in rows if row.get('lane') == 'site'], 'land-audit-stop')
        if rows:
            self.log(f'{len(rows)} checking server accepts held: the land audit stop ({STOP_FILE}) is on main')

    def chain(self, tips, rows, scratch, returned, batch=(), site=(), failed=None):
        main, repo = tips[MAIN], self.repo
        if rows and (git(repo, 'rev-parse', 'HEAD') != main
                or git(repo, '--no-optional-locks', 'status', '--porcelain', '--', 'tools', 'data',
                       'content/proposals', 'content/physics/problems', 'proofs', 'statements', 'reductions', timeout=90)):
            raise ValueError('publisher requires a clean checkout of the proposed main tip')
        spool, results = scratch / 'requests', scratch / 'results'
        spool.mkdir()
        names = {}
        for row in rows:
            name = f"1.{row['pr']}.1"
            if name in names:
                continue  # One row per pull request in a chain (one head of it can be current): the other waits.
            message = f"{row['path']} (#{row['pr']})"
            if (row['pr'], row['head']) in self.audit_marks:   # (as the dedicated writer's prepare(): None, not known)
                env = self.audit_marks[row['pr'], row['head']]
                message += f"\n\nLand-audit: leanfast {row['path']}" + (f" {env}" if env else '')
            message = message.encode()
            (spool / name).write_text(f"{row['pr']}\t{row['head']}\t{row['path']}\t{row['mode']}\t1\t"
                                      f"{base64.b64encode(message).decode('ascii')}\t-\n")
            names[name] = row
        return build_chain(repo, tips, spool, results, names, returned, batch, site, failed)

    def turn(self, width, gap, kill):
        # The turn's one ls-remote of main, journal and owner. A turn that pushes nothing waits a whole gap before the
        # next one, so an idle publisher reads the remote once per gap, not on every pass.
        self.not_before = max(self.not_before, time.time() + gap)
        self.fetch_budget = FetchBudget()   # The turn's GitHub fetches, until the next turn (budget()).
        if self.mirror is not None:
            self.mirror.begin_attempt()
            self.mirror.refresh()
            self.head_index = None
            try:
                self.head_index = writer_mirror.HeadIndex.load()
            except writer_mirror.Hold as error:
                if isinstance(error, writer_mirror.DownloadFailure) and error.kind == 'rate':
                    raise
                pass  # Uncertain PRs hold; independent site receipts can proceed.
            tips = self.mirror.sync(self.mirror.tips())
            self.remote_succeeded(inputs_pending=True)
            self.mirror_turn = True
            self.finalize_confirmed(tips)
        else:
            tips = self.tips_or_direct_fetch(width)
        if tips[OWNER] != self.owner:
            raise RuntimeError('publisher lost ownership')
        if tips[MAIN] != self.tips[MAIN] or tips[JOURNAL] != self.tips[JOURNAL]:
            # Only this publisher moves main while every lane offers; a maintainer (or a lane still pushing) did.
            self.rebuilds += 1
            self.log(f'main moved by another writer ({self.tips[MAIN][:12]} -> {tips[MAIN][:12]}): plan rebuilt')
        self.tips = tips
        self.drain_unknown_filing()
        rows = self.land_audit_rows(tips[MAIN], self.prepare(width, refresh=True))
        lanes = self.lanes
        if not rows and not lanes:
            return
        main = tips[MAIN]
        waiting_batch = sum(1 for row in lanes if row.get('lane') == 'batch')
        share = self.batch_share(width, waiting_batch, bool(rows))
        rows = one_revision_per_pr(rows)[:max(0, width - share)]
        if not rows and not self.checkout_main(tips):
            self.hold_lanes(lanes)   # main is not here and the budget is blocked (the backoff, a 429 stop): they wait.
            return
        held = publication_guard.hold_list(self.repo, main)
        batch, site = self.lane_candidates(lanes, max(0, width - len(rows)), len(rows), held,
                                           taken={int(row['pr']) for row in rows}, width=width)
        batch, site = self.lane_rows(main, batch, site, rows)
        # C1e: the per-turn byte cap (OMA_PUBLISHER_TURN_BYTES). Rows past it wait, undecided, for the next turn, where
        # the frontier offers them again first (their rank is the store's; nothing is returned or re-filed).
        rows, batch, site, capped = self.cap_bytes(rows, batch, site)
        gate = lambda: (publisher_control(self.root, self.deadline) is not None  # noqa: E731
                        and not (self.root / 'writer-stop').exists())
        for attempt in range(4):
            if not rows and not batch and not site:
                return
            built = self.build(tips, rows, batch, site, recheck=attempt > 0 or capped)
            if not built:
                return
            plan, merged = built
            # Mirror mode measures the final pack under the publication lock, immediately before staging.
            push_kill = kill if self.mirror is not None else turn_kill(
                kill, len({member['merge'] for member in plan['members']}))
            transport = self.transport or (None if self.mirror is not None else push_transport(self.repo, push_kill))
            started = time.monotonic()
            self.inflight = plan
            dropped = []
            # The eligibility read (GraphQL) and the ordinary filing order are the last steps before the push: they run
            # inside publish_chain, under the main lock and writer-dispatch.lock, after the chain is built and checked.
            final = lambda: self.final_check(main, merged, held, dropped)  # noqa: E731
            if self.mirror is not None:
                self.clock.failure = None
                self.clock.observed_tips = None
            if publish_chain(self.repo, plan, self.root, transport, gap, push_kill, self.clock, gate,
                             self.main_lock or MAIN_LOCK, final, self.root / 'writer-dispatch.lock'):
                self.owner = plan['owner_after']
                self.tips = {MAIN: plan['main_after'], JOURNAL: plan['journal_after'], OWNER: plan['owner_after']}
                if self.mirror is not None:
                    self.tips = getattr(self.clock, 'observed_tips', None) or self.mirror.tips()
                self.turns += 1
                landed_lanes = [row for row in merged if row.get('lane', 'pr') != 'pr']
                self.lane_merges += len(landed_lanes)
                self.pushes.append((len(merged), round(time.monotonic() - started, 1)))
                self.last_push_at = time.time()
                self.note_published()
                self.status(len(merged))
                if self.mirror is not None:
                    self.settled(plan, self.tips, observed_at=getattr(self.clock, 'observed_at', time.time()))
                else:
                    self.settled(plan)
                return
            if current_plan() is not None:
                if self.mirror is not None and getattr(self.clock, 'failure', None) is not None:
                    self.note_fetch([fetch_error(self.clock.failure)], 1)
                    self.save_fetch_waits()
                self.tips = None  # A staged attempt is reconciled or fenced by the next step.
                return
            self.inflight = None  # Not staged (the gate, the locks, the final read, the gap or stage refused).
            if self.mirror is not None and time.time() < self.fetch_not_before:
                return  # A throttled final read ends the pass, including mixed PR/site rebuilds.
            if not dropped:
                if self.mirror is not None and definite_reject(getattr(self.clock, 'failure', None)):
                    # release_rejected fenced this process's old owner.
                    self.owner = self.mirror.tips()[OWNER]
                self.tips = None
                return
            # A member was no longer eligible at the final read: the rest is built again, and read again, at once.
            gone = {row['id'] for row in dropped}
            rows = [row for row in merged if row.get('lane', 'pr') == 'pr' and row['id'] not in gone]
            batch = [row for row in merged if row.get('lane') == 'batch' and row['id'] not in gone]
            site = [row for row in merged if row.get('lane') == 'site' and row['id'] not in gone]
        self.tips = None

    def checkout_main(self, tips):
        """main's objects (another writer may have moved it) and HEAD at main, through the turn's budget: while it is
        blocked (the backoff, a stop on HTTP 429) the tips are not fetched (b981821 fetched them here twice in a turn
        stopped on 429). False when main is not here for that reason."""
        report = FetchOutcome()
        checkout_inputs(self.repo, tips, [], chunk=self.chunk(), report=report, budget=self.budget())
        if report.sent or report.failures:
            # (r2 review, Codex: a lane-only turn's tip fetch never reached note_fetch; tips alone never end a 429's)
            self.note_fetch(report.failures, report.sent, report.tips)
            self.save_fetch_waits()
        return not report.held

    def drain_unknown_filing(self):
        """Give every undecided PR row of unknown filing time (a 028-era row, filing_known false: its filing_at is
        to_timestamp(pr)) back to ordinary review. offer() closes a path to real-time offers while such a row is undecided
        on it (the two times are never compared), so one that stays in the store blocks the path; the re-review offers it
        again with its createdAt (publisher_offer.sh), which replaces the row (035 offer, in_use) with a known time.
        Never published as it is: select() leaves it out."""
        rows = [row for row in waiting() if row.get('filing_known') is False]
        if rows:
            return_to_review(self.root, rows, 'unknown-filing')
            self.log(f'{len(rows)} reviews of unknown filing time given back to review (offered again with their '
                     'filing time)')

    def batch_share(self, width, waiting_batch, prs_waiting):
        """The part of the width [batch] rows get while they wait: a quarter (at least one), so a steady supply of PR
        rows never starves them; PR rows take the rest. When that leaves PR rows nothing (width 1, or PR rows waiting
        and the share the whole width), the slot alternates between the two lanes turn by turn, so neither starves."""
        if not waiting_batch:
            return 0
        share = min(waiting_batch, max(1, width // 4))
        if prs_waiting and share >= width:
            self.batch_turn = not getattr(self, 'batch_turn', False)
            return share if self.batch_turn else 0
        return share

    def live_prs(self, main, members, held):
        """Live eligibility, also for rows the distribution index cannot cover."""
        if time.time() < self.fetch_not_before:
            return None

        def read(chunk):
            try:
                response = (self.read(chunk) if self.read is not None else
                            publication_guard.github_state(self.github_repo, chunk, allow_missing=True))
                if (writer_mirror.rate_limited(0, json.dumps(response)) if self.mirror is not None else
                        any(FETCH_RATE.search(str(error.get('message', ''))) or
                            error.get('type') == 'RATE_LIMITED' for error in response.get('errors', []))):
                    self.note_fetch(['rate'], 1)
                    self.save_fetch_waits()
                    if self.mirror is not None:
                        return None
                return response
            except subprocess.SubprocessError as error:
                self.note_fetch([fetch_error(error)], 1)
                self.save_fetch_waits()
                raise

        live = []
        for start in range(0, len(members), 32):
            part = publication_guard.planning_subset(self.github_repo, main, members[start:start + 32], read, held)
            if part is None:
                return None
            live.extend(part)
        return live

    def guard(self, main, members, held):
        """planning_subset over any number of members (64 a call); None unless every read is complete. Each pull
        request number is read once per snapshot, with one revision: the first (number, head) of it. Another head of a
        number already read is never eligible in this plan (9702379 read it in a second read, so two heads of one batch
        PR could both pass, each in a snapshot of its own, and land in one push). The plan holds one revision per number
        anyway (one_revision_per_pr, lane_candidates): this is the last guard."""
        first = {}
        for member in members:
            first.setdefault(member.pr, member)
        unique = list(first.values())
        if self.mirror is not None:
            self.guard_held = set()
            if time.time() < self.fetch_not_before or self.head_index is None:
                return None
            try:
                candidates = self.head_index.eligible(unique, held, main)
                self.guard_held.update(set(unique) - set(candidates))
                advertised = writer_mirror.advertised_heads(self.repo, [m.pr for m in candidates])
                # Query absent refs as well: NOT_FOUND can retire a deleted PR
                # without starving its valid siblings. A live PR with no ref holds.
                live = self.live_prs(main, candidates, held)
                if live is None:
                    self.guard_held.update(candidates)
                    return []
                self.guard_held.update(m for m in live if advertised.get(m.pr) != m.head)
                return [m for m in live if m not in self.guard_held]
            except (writer_mirror.Hold, AttributeError):
                self.guard_held.update(unique)
                return []
        reads = guard_reads()
        if reads > 1 and len(unique) > 32:
            # C1e: the same reads (one per 32 members, each validated alone against this main, any incomplete one
            # refusing the push), sent together: a 200-row turn holds the main lock for one GraphQL round, not seven.
            parts = [unique[start:start + 32] for start in range(0, len(unique), 32)]
            with ThreadPoolExecutor(min(reads, len(parts))) as pool:
                answers = list(pool.map(lambda part: publication_guard.planning_subset(
                    self.github_repo, main, part, self.read, held), parts))
            if any(part is None for part in answers):
                return None
            return [member for part in answers for member in part]
        eligible = []
        for start in range(0, len(unique), 64):
            part = publication_guard.planning_subset(self.github_repo, main, unique[start:start + 64], self.read, held)
            if part is None:
                return None
            eligible.extend(part)
        return eligible

    def ordinary_order_clear(self, rows):
        """Filing order again right before the push: the ordinary reviews (live order leases and saved file turns) are
        read once more, as the legacy writer does before it stages. The store re-checks its own order in stage() (no
        older undecided row on a member's path) and refuses older offers on a staged path until the push settles."""
        self.order_late = []
        if not rows:
            return True
        # The store's undecided PR rows as they are now (not the selection's frontier, which may be minutes old), read
        # while writer-dispatch.lock is held: a review that reserves its turn now waits for this push.
        blockers = writer_blockers(self.root, self.order_directory, waiting())
        late = [row for row in rows if not writer_turn_clear(blockers, row['pr'], row['path'], self.path_presence)]
        self.order_late = late
        if late:
            self.log(f"filing order changed before the push ({', '.join(f'#{row['pr']}' for row in late)} now behind "
                     'an older review): plan dropped, the rows wait')
        return not late

    def lane_candidates(self, lanes, batch_width, pr_count, held, taken=frozenset(), width=CHAIN_WIDTH):
        """The frontier's [batch] and [site] rows that are well formed, not held and not a receipt landing twice; any
        other goes back to its lane whole, with its reason. [batch] rows over this turn's width, and [site] rows over the
        stage's member limit, wait for the next turn. One revision of a pull request per plan: a [batch] row of a number
        `taken` by a PR row of this turn, or a later head of a batch already in it, waits (it is not returned: the head
        GitHub reports decides at the next turn's read which one lands)."""
        if not lanes:
            return [], []
        problems = {}
        for row in lanes:
            reason = lane_problem(row)
            if reason:
                problems.setdefault(reason, []).append(row)
        invalid = {id(row) for group in problems.values() for row in group}
        ready = [row for row in lanes if id(row) not in invalid]
        for row in [row for row in ready if row['lane'] == 'batch' and int(row['ref_key']) in held]:
            problems.setdefault('held', []).append(row)
        sites = [row for row in ready if row['lane'] == 'site']
        if sites:
            ids = ','.join(str(row['id']) for row in sites)
            twice = {int(value) for value in store(
                f'SELECT id FROM unnest(ARRAY[{ids}]::bigint[]) id WHERE merger_handoff.site_duplicate(id);').split()}
            problems.setdefault('duplicate-receipt', []).extend(row for row in sites if row['id'] in twice)
        for reason, group in problems.items():
            self.return_lanes(group, reason)
        returned = {row['id'] for group in problems.values() for row in group}
        numbers, batch = set(taken), []
        for row in ready:
            if row['lane'] != 'batch' or row['id'] in returned or int(row['ref_key']) in numbers:
                continue
            numbers.add(int(row['ref_key']))
            batch.append(row)
        batch = batch[:batch_width]
        site = [row for row in ready if row['lane'] == 'site' and row['id'] not in returned]
        return batch, self.same_claim_order(site, max(0, self.member_limit(width) - pr_count - len(batch)))

    def member_limit(self, width):
        """Members a plan may hold (035 stage() refuses more than stage_members). Up to CHAIN_WIDTH: 500, as before. A
        wider control: FRONTIER_LIMIT, capped by the store's own stage_members (500 until 036 is applied), so a wide
        control on an unmigrated store plans what stage() accepts."""
        cap = member_cap(width)
        if cap <= LEGACY_MEMBERS:
            return cap
        try:
            return max(1, min(cap, int(store('SELECT stage_members FROM merger_handoff.effective_limits();'))))
        except ValueError:
            return LEGACY_MEMBERS

    def same_claim_order(self, site, limit):
        """Round 11: a claim's statement (or reduction) and the proof checked against it are rows of their own. The
        turn's [site] rows, in rank order (filing_at, seq, id) up to `limit`, without any row whose prerequisite in its
        claim's set (unit_files) is another undecided row of that claim, filed no later, that is not landing in this
        turn: it waits for that row (deferred, never returned; transitively), so the two land together or the
        prerequisite first. A prerequisite row filed LATER is never waited for (no wait goes to a later rank, so rows
        never wait for each other); its dependent lands only if that version is already on main, else it goes back
        (prerequisite-dropped, lane_inputs_problem), as does one whose prerequisite row was returned."""
        if not site:
            return []
        claims = ','.join(sorted({literal(row['landing']['claim']) for row in site}))
        undecided = {}
        for line in store("SELECT r.id || '|' || (r.landing->>'claim') || '|' || f.path || '|' || f.blob || '|' || "
                          "extract(epoch FROM f.filing_at)::numeric || '|' || f.seq FROM merger_handoff.review r "
                          "JOIN merger_handoff.review_file f ON f.review_id = r.id WHERE r.lane = 'site' AND "
                          f"r.disposition IS NULL AND r.landing->>'claim' = ANY(ARRAY[{claims}]::text[]);").splitlines():
            item, claim, path, blob, filed, seq = line.split('|')
            undecided[int(item)] = (claim, path, blob, (float(filed), int(seq), int(item)))
        site = sorted((row for row in site if row['id'] in undecided), key=lambda row: undecided[row['id']][3])[:limit]
        landing = {row['id'] for row in site}
        # C1d: the undecided rows by (claim, path, blob), so each prerequisite is one lookup, not a scan of every
        # undecided row (O(N^2) for a 1,500-row turn).
        by_file = {}
        for other, (c, p, b, r) in undecided.items():
            by_file.setdefault((c, p, b), []).append((r, other))
        deferred = []
        while True:
            late = []
            for row in site:
                claim, path, _, rank = undecided[row['id']]
                unit = unit_files(row)
                seen = set()
                while (pre := prerequisite_of(path)) and pre not in seen and pre in unit:
                    seen.add(pre)
                    if any(other not in landing and r < rank for r, other in by_file.get((claim, pre, unit[pre]), ())):
                        late.append(row)
                        break
                    path = pre
            if not late:
                break
            deferred.extend(late)
            gone = {row['id'] for row in late}
            landing -= gone
            site = [row for row in site if row['id'] not in gone]
        if deferred:
            self.log(f'{len(deferred)} [site] rows wait for a prerequisite of their claim filed no later')
        return site

    def lane_rows(self, main, batch, site, rows):
        """The candidates that can land on the proposed tree (main, then the PR chain `rows`, then earlier lane rows):
        objects fetched (a [batch] head commit too), each file at main (path-on-main, no-incumbent, not-shorter,
        headers-removed), then lane_inputs_problem (flags, prerequisites, the lint when its inputs changed). Any failing
        row goes back whole with its reason; one row that cannot be checked never holds up the others."""
        if not batch and not site:
            return [], []
        if not self.checkout_main(self.tips):
            self.hold_lanes(batch + site)   # main is not here and the budget is blocked: nothing is checked, they wait.
            return [], []
        problems, held = {}, set()
        out = lambda row: id(row) in held or any(  # noqa: E731
            id(row) in {id(r) for r in group} for group in problems.values())
        self.lane_fetch(batch + site, problems, held)
        try:
            flagged = flagged_ids(self.repo, main)
        except (ValueError, subprocess.CalledProcessError) as error:
            self.log(f'review flags unreadable at main ({type(error).__name__}): no lane row this turn')
            for reason, group in problems.items():
                self.return_lanes(group, reason)
            return [], []
        self.lane_checks = {key: value for key, value in self.lane_checks.items() if key[0] == main}
        self.prefetch_trees(main, [row for row in batch + site if not out(row)])

        def problem(row, chain, units, proved=None):
            if writer_mirror.enabled():
                return self.lane_check(main, row, chain, flagged, units, proved=proved)
            return self.lane_check(main, row, chain, flagged, units)

        chain = {row['path']: row['blob'] for row in rows}
        units = {row['path']: lane_unit(row) for row in rows}
        kept_batch = []
        for row in batch:
            if out(row):
                continue
            reason = problem(row, chain, units)
            if reason:
                problems.setdefault(reason, []).append(row)
                continue
            kept_batch.append(row)
            chain.update((item['path'], item['blob']) for item in row['files'])
            units.update((item['path'], lane_unit(row)) for item in row['files'])
        # The [site] rows land in ONE commit: each is checked with the others' files on the tree; a row that fails goes,
        # and the rest are checked again without it (a statement it carried is then missing for the others).
        kept_site = [row for row in site if not out(row)]
        while True:
            together, together_units = dict(chain), dict(units)
            for row in kept_site:
                together.update((item['path'], item['blob']) for item in row['files'])
                together_units.update((item['path'], lane_unit(row)) for item in row['files'])
            failing = []
            proved = dict(chain)
            for row in kept_site:
                reason = problem(row, together, together_units, proved)
                if reason:
                    problems.setdefault(reason, []).append(row)
                    failing.append(row)
                else:
                    proved.update((item['path'], item['blob']) for item in row['files'])
            if not failing:
                break
            failed = {id(row) for row in failing}
            kept_site = [row for row in kept_site if id(row) not in failed]
        for reason, group in problems.items():
            self.return_lanes(group, reason)
        return kept_batch, kept_site

    def lane_fetch(self, rows, problems, held):
        """The lane rows' objects (fetch_lane_objects) and checked bases, FETCH_LANE_CHUNK refs a fetch, within the
        turn's budget as lanes see it (FETCH_LANE_CALLS of their own, which PR fetches cannot take, and what the PR rows
        left), the publisher's backoff and its stop on HTTP 429; their failures back the PR fetches off too. A row whose
        missing ref Git named as gone, or that was fetched and is still incomplete, goes back (objects-missing,
        checked-base-missing). A row whose refs only wait (not tried: the budget, the backoff; or a transient failure)
        sits this turn out, undecided (`held`), until FETCH_DEFER_LIMIT after its first such miss; then it goes back.
        A timeout that leaves shallow.lock ends the fetches: raised by the objects' (as before), not by the bases'."""
        if self.mirror is not None:
            now = time.time()
            for row in rows:
                key = wait_key(row)
                if self.lane_inputs_missing(row):
                    self.lane_waits.setdefault(key, now)
                    self.dropped_lane_waits.pop(key, None)
                    held.add(id(row))
                elif key in self.lane_waits:
                    self.forget_lane_wait(key)
            self.save_fetch_waits()
            return
        waits = getattr(self, 'lane_waits', None)
        if waits is None:
            waits = self.lane_waits = {}
        self.reconcile_lane_waits(time.time(), {wait_key(row) for row in rows})
        budget = self.budget().lane()
        report = FetchOutcome()
        incomplete = {id(row) for row in fetch_lane_objects(self.repo, rows, budget, report)}
        bases = {row['checked_base'] for row in rows}
        absent = bases - local_commits(self.repo, bases)
        if absent:
            try:
                report.merge(fetch_in_chunks(self.repo, [], absent, FETCH_LANE_CHUNK, budget=budget))
            except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
                if not (self.repo / '.git/shallow.lock').exists():
                    raise
                # (round 2) It ends these fetches, not the turn; run() then restarts the publisher in a fresh checkout.
                budget.stop('shallow.lock')
                report.failures.append(fetch_error(error))
                report.waiting |= absent
                self.log('a checked base fetch left shallow.lock: no more fetches this turn')
        if report.sent or report.failures:
            self.note_fetch(report.failures, report.sent)
            self.save_fetch_waits()   # (the backoff a lane fetch set is kept at once)
        present = local_commits(self.repo, bases)
        now, waiting = time.time(), []
        for row in rows:
            key = wait_key(row)
            missing = {}
            if id(row) in incomplete:
                missing[row['landing']['objects_ref']] = 'objects-missing'
            if row['checked_base'] not in present:
                missing[row['checked_base']] = 'checked-base-missing'
            if not missing:
                if key in waits:
                    self.forget_lane_wait(key)   # (its inputs are here)
                continue
            if key not in waits:
                waits[key] = now
                self.__dict__.setdefault('dropped_lane_waits', {}).pop(key, None)
            first = waits[key]
            if (set(missing) <= report.waiting and not set(missing) & report.gone
                    and now - first < FETCH_DEFER_LIMIT):
                held.add(id(row))
                waiting.append(row)
                continue
            # Goes back (lane_rows: return_lanes); its wait ends only once the store has confirmed the return.
            problems.setdefault(next(iter(missing.values())), []).append(row)
        self.save_fetch_waits()
        if waiting:
            why = '/'.join(sorted(set(report.failures))) or 'not tried'
            self.log(f'lane fetch: {len(report.waiting)} refs not fetched ({why}): {len(waiting)} lane rows wait')

    def forget_lane_wait(self, key):
        """End a lane row's wait (inputs here, return confirmed, offer gone): a later save does not take it back."""
        if getattr(self, 'lane_waits', None) is not None:
            self.lane_waits.pop(key, None)
        self.__dict__.setdefault('dropped_lane_waits', {})[key] = time.time()

    def return_lanes(self, rows, reason):
        """return_lane, then (the store confirmed it: return_lane raises otherwise) the rows' waits end and are kept."""
        if not rows:
            return
        return_lane(rows, reason)
        waits = getattr(self, 'lane_waits', None) or {}
        ended = [wait_key(row) for row in rows if wait_key(row) in waits]
        for key in ended:
            self.forget_lane_wait(key)
        if ended:
            self.save_fetch_waits()

    def lane_inputs_missing(self, row):
        """Why a well formed lane row cannot land from local objects: 'objects-missing', 'checked-base-missing', or
        None (everything is here). Local reads only (no GitHub)."""
        if lane_objects_missing(self.repo, row):
            return 'objects-missing'
        if not local_commits(self.repo, {row['checked_base']}):
            return 'checked-base-missing'
        return None

    def hold_lanes(self, rows):
        """Lane rows that cannot be fetched now (the backoff, a 429 stop, main not here): a wait starts for each well
        formed one whose inputs are not here, so its FETCH_DEFER_LIMIT deadline runs even while nothing can be asked
        of GitHub (b981821 recorded none: 120 lane rows an hour stayed undecided). Kept at once. Then the waits at their
        deadline go back (expire_lane_waits): a turn that holds its lane rows (main not here, the budget blocked) keeps
        its tips, so the pass without tips that 100640b expired them on may not come for the rest of the hour."""
        waits = getattr(self, 'lane_waits', None)
        if waits is None:
            waits = self.lane_waits = {}
        now, started = time.time(), False
        for row in rows:
            try:
                if lane_problem(row) or wait_key(row) in waits or not self.lane_inputs_missing(row):
                    continue
            except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError):
                continue
            waits[wait_key(row)] = now
            self.__dict__.setdefault('dropped_lane_waits', {}).pop(wait_key(row), None)
            started = True
        if started:
            self.save_fetch_waits()
        self.expire_lane_waits()

    def reconcile_lane_waits(self, now, shown=frozenset(), force=False):
        """{wait_key: row} of the lane waits whose offer is still undecided, from the store's waiting() lane rows, read
        when a wait not in `shown` is due, every FETCH_RECONCILE seconds, or forced. A wait whose row is no longer
        undecided (landed, returned, offered again: new offered_at) is forgotten, not pruned by age."""
        waits = getattr(self, 'lane_waits', None) or {}
        unseen = [key for key in waits if key not in shown]
        if not unseen or not force and now - getattr(self, 'lane_waits_read_at', 0.0) < FETCH_RECONCILE and not any(
                now - waits[key] >= FETCH_DEFER_LIMIT for key in unseen):
            return {}
        lanes = []
        waiting(lanes=lanes)
        self.lane_waits_read_at = now
        stored = {wait_key(row): row for row in lanes}
        for key in unseen:
            if key not in stored:
                self.forget_lane_wait(key)
        return {key: stored[key] for key in waits if key in stored}

    def expire_lane_waits(self):
        """Lane waits at their deadline, on every pass whether or not a turn checks them (prepare(), hold_lanes(), and
        before the ls-remote of a pass without tips): each is checked against the store first (reconcile_lane_waits);
        a row whose inputs are still not here goes back to its lane (objects-missing, checked-base-missing; a malformed
        one with its reason), and its wait ends once the return is confirmed. Inputs here meanwhile: the wait ends, the
        row stays for the next turn. Store and local reads only (no GitHub), and the store only when a wait is due or
        every FETCH_RECONCILE seconds."""
        waits = getattr(self, 'lane_waits', None)
        if not waits:
            return
        now = time.time()
        due = [key for key, first in waits.items() if now - first >= FETCH_DEFER_LIMIT]
        if not due and now - getattr(self, 'lane_waits_read_at', 0.0) < FETCH_RECONCILE:
            return
        stored = self.reconcile_lane_waits(now, force=True)
        rows = [stored[key] for key in due if key in stored]
        if not rows:
            return
        try:
            if not writer_mirror.enabled():
                site_blobs_from_store(self.repo, rows)   # Mirror expiry is local-only.
        except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError):
            pass
        back = {}
        for row in rows:
            reason = lane_problem(row)
            if reason is None:
                try:
                    reason = self.lane_inputs_missing(row)
                except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError):
                    reason = 'objects-missing'
            if reason is None:
                self.forget_lane_wait(wait_key(row))
                continue
            back.setdefault(reason, []).append(row)
        for reason, group in back.items():
            self.log(f'{len(group)} lane rows not fetched within {FETCH_DEFER_LIMIT}s of their first miss: returned '
                     f'({reason})')
            self.return_lanes(group, reason)

    def prefetch_trees(self, main, rows, landings=None):
        """C1d: one ls-tree per commit (main, each checked_base, each landing commit) for every path the lane checks of
        these rows can read: their files and every file's prerequisite chain."""
        trees = getattr(self, 'trees', None)
        if trees is None or not rows:
            return
        trees.retain(main)
        wanted = {}
        for row in rows:
            paths = set()
            for item in row['files']:
                paths.add(item['path'])
                paths.update(prerequisite_chain(item['path']))
            commits = [main, row['checked_base']] + ([landings[row['id']]] if landings and row['id'] in landings else [])
            for commit in commits:
                wanted.setdefault(commit, set()).update(paths)
        for commit, paths in wanted.items():
            trees.load(commit, paths)

    def cap_bytes(self, rows, batch, site):
        """C1e: the turn's members up to OMA_PUBLISHER_TURN_BYTES of new blobs (each blob counted once). The rest wait
        for a later turn as they are (not returned: undecided rows keep their rank in the store).
        Round 1:
        - Lanes, not one landing-order list: each lane (PR rows, [batch], [site]) is taken in its own rank order and
          stops at its first unit that does not fit (rank is never skipped within a lane), while the other lanes go on.
          A lane whose head unit waited for the cap (nothing of it landed) goes first in the next turn (the lane that
          waited the most turns in a row first, then PR, [batch], [site]), so heavy PR traffic can never starve [batch]
          (its reservation, batch_share) or [site]; of two such lanes the other one then goes first the turn after.
        - A [site] row goes with its prerequisite chain as ONE unit: the rows of this turn of its own claim that supply
          a prerequisite it was checked against (unit_files), transitively, whatever their rank. So no kept row is ever
          dropped afterwards for a prerequisite that waits, and a turn with members always lands at least one unit.
        - The first unit of the turn always goes, however large: a single row over the cap lands alone (its lane goes
          first once it has waited), never waits forever.
        (rows, batch, site, capped)."""
        cap = turn_bytes()
        lanes = {'pr': list(rows), 'batch': list(batch), 'site': list(site)}
        waits = getattr(self, 'cap_waits', None)
        if waits is None:
            waits = self.cap_waits = {}
        if not cap or not any(lanes.values()):
            waits.clear()
            return rows, batch, site, False
        blobs = lambda lane, row: [row['blob']] if lane == 'pr' else [item['blob'] for item in row['files']]  # noqa
        sizes = blob_sizes(self.repo, {blob for lane, group in lanes.items() for row in group
                                       for blob in blobs(lane, row)})
        units = self.site_units(lanes['site'])
        seen, total, taken = set(), 0, set()
        order = sorted(lanes, key=lambda lane: (-waits.get(lane, 0), ('pr', 'batch', 'site').index(lane)))
        deferred, head = set(), set()
        for lane in order:
            for index, row in enumerate(lanes[lane]):
                if id(row) in taken:
                    continue  # (a prerequisite already taken with an earlier [site] unit)
                unit = [row] if lane != 'site' else [member for member in units[id(row)] if id(member) not in taken]
                new = {blob for member in unit for blob in blobs(lane, member)} - seen
                added = sum(sizes.get(blob, 0) for blob in new)
                if taken and total + added > cap:
                    deferred.add(lane)
                    if index == 0:
                        head.add(lane)
                    break
                seen |= new
                total += added
                taken.update(id(member) for member in unit)
        for lane in lanes:
            waits[lane] = waits.get(lane, 0) + 1 if lane in head else 0
        if not deferred:
            return rows, batch, site, False
        out_rows = [row for row in rows if id(row) in taken]
        out_batch = [row for row in batch if id(row) in taken]
        kept_site = [row for row in site if id(row) in taken]
        # (a safety net, never expected to drop anything: a kept [site] row whose same-claim prerequisite row waits)
        waiting = [row for row in site if id(row) not in taken]
        while waiting:
            held = {(row['landing']['claim'], item['path'], item['blob']) for row in waiting for item in row['files']}
            late = [row for row in kept_site
                    if any((row['landing']['claim'], pre, blob) in held for pre, blob in unit_files(row).items()
                           if any(pre in prerequisite_chain(item['path']) for item in row['files']))]
            if not late:
                break
            gone = {id(row) for row in late}
            kept_site = [row for row in kept_site if id(row) not in gone]
            waiting = late
        waited = len(rows) + len(batch) + len(site) - len(out_rows) - len(out_batch) - len(kept_site)
        self.byte_waits += waited
        self.log(f"turn byte cap {cap}: {waited} rows wait for the next turn (this one: {total} bytes of new blobs; "
                 f"lanes first next turn: {', '.join(sorted(head)) or 'none'})")
        return out_rows, out_batch, kept_site, True

    @staticmethod
    def site_units(site):
        """{id(row): [rows]} for each [site] row of this turn: the row and every row of this turn that supplies, in
        its own claim, a prerequisite it was checked against (unit_files: the same path and blob), transitively; in
        the turn's order (the landing order is the build's: all [site] rows land in one commit). Round 1 (C1e): the
        byte cap budgets these as one unit."""
        by_file = {}
        for row in site:
            for item in row['files']:
                by_file.setdefault((row['landing']['claim'], item['path'], item['blob']), []).append(row)
        position = {id(row): index for index, row in enumerate(site)}
        suppliers = {}
        for row in site:
            claim, unit, direct = row['landing']['claim'], unit_files(row), []
            for item in row['files']:
                for pre in prerequisite_chain(item['path']):
                    if pre in unit:
                        direct.extend(other for other in by_file.get((claim, pre, unit[pre]), ()) if other is not row)
            suppliers[id(row)] = direct
        units = {}
        for row in site:
            closure, todo = {id(row): row}, [row]
            while todo:
                for other in suppliers[id(todo.pop())]:
                    if id(other) not in closure:
                        closure[id(other)] = other
                        todo.append(other)
            units[id(row)] = sorted(closure.values(), key=lambda member: position[id(member)])
        return units

    def lane_check(self, main, row, chain, flagged, units=None, proved=None):
        """None when the row can land on main with `chain` ({path: blob} landing before or with it, landed by the
        units {path: lane_unit}); else its reason."""
        trees = getattr(self, 'trees', None)
        try:
            if site_fast(row) and self.land_stop(main):
                return 'land-audit-stop'   # (no path: every such row of the turn goes back in one return_lane call)
            reason = proof_rules_problem(self.repo, main, row, trees)
            if reason:
                return reason
            for item in row['files']:
                reason = file_problem(self.repo, main, item, trees)
                if reason:
                    return f"{reason} {item['path']}"
            return lane_inputs_problem(self.repo, main, row, chain, flagged, getattr(self.pool, 'id_cache', None),
                                       self.lane_checks, units, trees, proved=proved)
        except (ValueError, OSError, subprocess.CalledProcessError):
            return 'check-error'

    def build(self, tips, rows, batch, site, recheck=False):
        """The push for these candidates, with every lane member checked again on what actually lands before or with
        it. A member that cannot be built, or a PR row group_commits refuses, is left out; then every lane member is
        checked again on the members that remain (lane_check: its prerequisites, the lint on the proposed tree), and a
        member whose check now fails (a proof whose statement was in a row just dropped) is returned and the push built
        again without it, until nothing more is dropped: dependents go transitively (a fixpoint). Last, the final
        tree is verified independently (landed_tree_problem, on each member's own landing commit). None, or (plan,
        merged)."""
        main = tips[MAIN]
        lost = recheck  # (members dropped since lane_rows checked the candidates: every lane member is checked again)
        while True:
            returned, failed = [], []
            with TemporaryDirectory(dir=self.repo.parent) as directory:
                prepared = self.chain(tips, rows, Path(directory), returned, batch, site, failed)
            self.return_rows(returned, 'chain-refused')
            return_lane(failed, 'unbuildable')
            if not prepared:
                return None
            plan, merged = prepared
            lost = lost or bool(returned or failed)
            problems = self.landed_problems(main, plan, merged, recheck=lost)
            if not problems:
                return plan, merged
            for reason, group in problems.items():
                return_lane(group, reason)
            gone = {row['id'] for group in problems.values() for row in group}
            self.log(f'{len(gone)} lane rows dropped: they depend on what is no longer in the push; built again')
            rows = [row for row in merged if row.get('lane', 'pr') == 'pr']
            batch = [row for row in merged if row.get('lane') == 'batch' and row['id'] not in gone]
            site = [row for row in merged if row.get('lane') == 'site' and row['id'] not in gone]
            lost = True
            if not rows and not batch and not site:
                return None

    def landed_problems(self, main, plan, merged, recheck):
        """{reason: [lane rows]} that cannot land in this plan. recheck: members were left out since lane_rows checked
        the candidates, so each lane member's own checks run again on the chain that actually precedes it."""
        members = [row for row in merged if row.get('lane', 'pr') != 'pr']
        if not members:
            return {}
        merges = {member['id']: member['merge'] for member in plan['members']}
        landing = {row['path'] for row in merged if row.get('lane', 'pr') == 'pr'}
        landing.update(item['path'] for row in members for item in row['files'])
        # Every path an undecided row of the store holds (a row waiting behind another, not in this turn's frontier,
        # included), and the selection's (a row returned this turn is decided now, and still counts).
        pending = set(store('SELECT DISTINCT f.path FROM merger_handoff.review_file f JOIN merger_handoff.review r '
                            'ON r.id = f.review_id WHERE r.disposition IS NULL;').split())
        pending.update(row['path'] for row in self.frontier_rows)
        for row in self.lanes:
            pending.update(item['path'] for item in row.get('files') or () if isinstance(item, dict))
        pending -= landing
        # What each member's own unit lands (its files, and for [site] its claim's rows in this push), by blob.
        supplied = {}
        for row in members:
            supplied.setdefault(lane_unit(row), {}).update((item['path'], item['blob']) for item in row['files'])
        chains = {}
        if recheck:
            chain = {row['path']: row['blob'] for row in merged if row.get('lane', 'pr') == 'pr'}
            units = {row['path']: lane_unit(row) for row in merged if row.get('lane', 'pr') == 'pr'}
            for row in members:
                if row['lane'] == 'batch':
                    chains[row['id']] = (dict(chain), dict(units))
                    chain.update((item['path'], item['blob']) for item in row['files'])
                    units.update((item['path'], lane_unit(row)) for item in row['files'])
            together, together_units = dict(chain), dict(units)
            for row in members:
                if row['lane'] == 'site':
                    together.update((item['path'], item['blob']) for item in row['files'])
                    together_units.update((item['path'], lane_unit(row)) for item in row['files'])
            chains.update((row['id'], (together, together_units)) for row in members if row['lane'] == 'site')
            flagged = flagged_ids(self.repo, main)
        problems = {}
        proved = {row['path']: row['blob'] for row in merged if row.get('lane', 'pr') == 'pr'}
        trees = getattr(self, 'trees', None)
        if trees is not None:
            try:
                self.prefetch_trees(main, members, landings=merges)
            except (ValueError, OSError, subprocess.SubprocessError):
                pass  # (each check then reads its own entries, and reports its own error)
        for row in members:
            reason = None
            if recheck:
                chain, units = chains[row['id']]
                if writer_mirror.enabled():
                    reason = self.lane_check(main, row, chain, flagged, units, proved=proved)
                else:
                    reason = self.lane_check(main, row, chain, flagged, units)
            if not reason:
                try:
                    reason = landed_tree_problem(self.repo, main, row, merges[row['id']], pending,
                                                 supplied[lane_unit(row)], trees)
                except (ValueError, OSError, subprocess.CalledProcessError):
                    reason = 'check-error'
            if reason:
                problems.setdefault(reason, []).append(row)
            else:
                proved.update((item['path'], item['blob']) for item in row['files'])
        return problems

    def final_check(self, main, merged, held, dropped):
        """Right before the push, under the main lock and writer-dispatch.lock (no ordinary review can reserve a path
        meanwhile: tools/merger_order.sh takes that lock shared): the turn's one GraphQL read of the PR rows and [batch]
        rows (each still an open pull request into main, not a draft, at the offered head) and the hold list, then the
        filing order of the ordinary reviews, read again from the store (waiting()) and the live leases and saved turns.
        True: push. Else a member is no longer eligible (a PR row or [batch] row is returned; a PR row behind an older
        review only waits; both are added to `dropped`), or the read was incomplete (nothing is dropped: no positive
        evidence, no push this turn)."""
        # (the land audit's stop, read again on the main the chain is built on and pushed onto (the push is fenced on
        # it), as tools/git_merge.sh and the dedicated writer do right before their push: a checking server's accept
        # is held, never dropped: a PR row goes back to review marked held, a [site] row back to its lane)
        if self.mirror is not None:
            # Applies to site-only turns too. Re-read the index after a long
            # build, and fail closed before dropping rows or staging anything.
            if time.time() < self.fetch_not_before:
                return False
            self.mirror.check_fresh()
            held_rows = [row for row in merged if row.get('lane', 'pr') != 'site'
                         and int(row['pr'] if row.get('lane', 'pr') == 'pr' else row['ref_key']) in held]
            if held_rows:
                self.return_rows([row for row in held_rows if row.get('lane', 'pr') == 'pr'], 'held')
                self.return_lanes([row for row in held_rows if row.get('lane') == 'batch'], 'held')
                dropped.extend(held_rows)
                merged = [row for row in merged if row not in held_rows]
            self.head_index = None
            try:
                self.head_index = writer_mirror.HeadIndex.load()
            except writer_mirror.Hold as error:
                if isinstance(error, writer_mirror.DownloadFailure) and error.kind == 'rate':
                    raise
                pass
            uncertain = [row for row in merged if row.get('lane', 'pr') != 'site' and (
                self.head_index is None or not self.head_index.usable(
                    Revision(int(row['pr'] if row.get('lane', 'pr') == 'pr' else row['ref_key']), row['head']), main))]
            # Incomplete index evidence never returns a row. Independently check
            # live state before holding: local closed/retargeted rows have no
            # missing-object deadline and would otherwise pin paths forever.
            heads = {}
            for row in uncertain:
                heads.setdefault(int(row['pr'] if row.get('lane', 'pr') == 'pr' else row['ref_key']), row['head'])
            live = self.live_prs(main, [Revision(n, h) for n, h in heads.items()], held) if heads else None
            if live is not None:
                current = set(live)
                changed = [row for row in uncertain
                           if (n := int(row['pr'] if row.get('lane', 'pr') == 'pr' else row['ref_key'])) in heads
                           and row['head'] == heads[n] and Revision(n, row['head']) not in current]
                self.return_rows([row for row in changed if row.get('lane', 'pr') == 'pr'], 'pr-changed')
                self.return_lanes([row for row in changed if row.get('lane') == 'batch'], 'pr-changed')
            dropped.extend(uncertain)  # Rebuild without holds or independently confirmed moved heads.
            merged = [row for row in merged if row not in uncertain]
            if time.time() < self.fetch_not_before:
                return False
        stopped = [row for row in merged if ((row['pr'], row['head']) in self.audit_marks
                                             if row.get('lane', 'pr') == 'pr' else site_fast(row))]
        if stopped and land_stopped(self.root, self.repo, main):
            self.hold_audited(stopped)
            dropped.extend(stopped)
            return False
        prs = [row for row in merged if row.get('lane', 'pr') == 'pr']
        batch = [row for row in merged if row.get('lane') == 'batch']
        heads = {}
        for row in prs + batch:
            heads.setdefault(int(row['pr'] if row.get('lane', 'pr') == 'pr' else row['ref_key']), row['head'])
        later = [row for row in prs + batch
                 if heads[int(row['pr'] if row.get('lane', 'pr') == 'pr' else row['ref_key'])] != row['head']]
        if later:
            # One revision of a pull request per plan: another head of a number waits (the plan is built again).
            dropped.extend(later)
            prs = [row for row in prs if row not in later]
            batch = [row for row in batch if row not in later]
        if prs or batch:
            members = ([Revision(row['pr'], row['head']) for row in prs]
                       + [Revision(int(row['ref_key']), row['head']) for row in batch])
            eligible = self.guard(main, members, held)
            if eligible is None:
                self.not_before = time.time() + 30  # No positive evidence: no push, and no hammering of GraphQL.
                return False
            current = {(member.pr, member.head) for member in eligible}
            late_prs = [row for row in prs if (row['pr'], row['head']) not in current]
            late_batch = [row for row in batch if (int(row['ref_key']), row['head']) not in current]
            uncertain = getattr(self, 'guard_held', set()) if self.mirror is not None else set()
            self.return_rows([row for row in late_prs if Revision(row['pr'], row['head']) not in uncertain],
                             'pr-changed')
            return_lane([row for row in late_batch if Revision(int(row['ref_key']), row['head']) not in uncertain],
                        'pr-changed')
            dropped.extend(late_prs + late_batch)
            prs = [row for row in prs if row not in late_prs]
        if not self.ordinary_order_clear(prs):
            dropped.extend(self.order_late)
        # (the final reservation of every path the push lands, last, while .github/path-reserve is on on this main
        # (tools/path_reserve.sh): a row with a path the site reserved for a receipt credited at acceptance is held, not
        # returned: it waits in the store (the plan is built again without it); no answer: nothing pushed this turn)
        if not dropped and path_reserve_on(self.repo, main):
            reserved_out, answered = reserve_paths(merged)
            if not answered:
                self.not_before = time.time() + 30
                return False
            if reserved_out:
                self.log(f'{len(reserved_out)} rows held: a path is reserved by the site for a receipt credited at acceptance')
                dropped.extend(reserved_out)
        return not dropped

    def sweep_staging(self):
        """Delete [site] staging tags (refs/tags/oma-lane/site/<claim>/<commit12>) whose row is decided, or that no
        row names after STAGING_SWEEP seconds (a lane that died between staging and offering), or at once when its
        claim started STAGING_ORPHAN seconds ago (round 9: whatever this process has seen). One ls-remote and at most
        one push per sweep, once lane rows have been seen (or the gate below holds), and at least every
        STAGING_IDLE_SWEEP seconds where staging was ever used (round 11: never otherwise, not even at the start). None
        under the fetch backoff (100640b read the tags with ls-remote there too): the sweep runs once it ends."""
        if self.mirror is not None:
            return
        now = time.time()
        if now - self.staging_swept < STAGING_SWEEP or now < self.fetch_not_before:
            return
        # Gated on lane rows seen by this process, the lanes switch (.github/publisher-lanes "use <expiry>"), or the
        # store's own record of [site] rows (undecided, or decided in the last week): a publisher restarted after the
        # switch went off still deletes the tags of the rows the lanes offered before (round 4: the switch alone is
        # no record of what was staged).
        active = self.lanes_seen or lanes_switch_on(self.root)
        marker = self.root / STAGING_MARKER
        if active and not marker.exists():
            marker.touch()  # (durable: a later process sweeps the orphans of a lane that staged and died unoffered)
        if not active and store(
                "SELECT exists (SELECT FROM merger_handoff.review WHERE lane = 'site' AND (disposition IS NULL "
                "OR decided_at > clock_timestamp() - interval '7 days'));") != 't':
            # Round 11 (Codex P2): the idle sweep only where staging was ever used: the marker, or any [site] row the
            # store ever held. With PB4 never enabled the sweep reads nothing remote (round 10 read the tags at every
            # process start and hourly).
            used = marker.exists() or store(
                "SELECT exists (SELECT FROM merger_handoff.review WHERE lane = 'site');") == 't'
            if not used or now - self.staging_idle < STAGING_IDLE_SWEEP:
                self.staging_swept = now  # (the gate read again at the next STAGING_SWEEP, not on every pass)
                return
        self.staging_swept = self.staging_idle = now
        tags = {}
        for line in git(self.repo, 'ls-remote', '--refs', 'origin', STAGING_TAGS + '*').splitlines():
            oid, ref = line.split('\t')
            if OID.fullmatch(oid) and re.fullmatch(r'refs/tags/oma-lane/site/c[0-9]{1,64}/[0-9a-f]{12}', ref):
                tags[ref] = oid
        self.staging_seen = {ref: seen for ref, seen in self.staging_seen.items() if ref in tags}
        if not tags:
            return
        refs = sorted(tags)
        names = ','.join(literal(ref) for ref in refs)
        states = dict(line.split('|', 1) for line in store(
            "SELECT landing->>'objects_ref', bool_or(disposition IS NULL) FROM merger_handoff.review "
            f"WHERE lane = 'site' AND landing->>'objects_ref' = ANY(ARRAY[{names}]) "
            "GROUP BY 1;").splitlines() if '|' in line)
        stale = []
        for ref in refs:
            seen = self.staging_seen.setdefault(ref, (tags[ref], now))
            if states.get(ref) == 'f' or (ref not in states and (now - seen[1] >= STAGING_SWEEP
                                                                  or now - claim_started(ref) >= STAGING_ORPHAN)):
                stale.append(ref)
        if stale:
            try:
                git(self.repo, 'push', '--quiet', 'origin', *(f':{ref}' for ref in stale[:200]), timeout=60)
            except subprocess.SubprocessError:
                pass  # Best effort: the next sweep tries again.
            self.log(f'deleted {min(len(stale), 200)} stale staging tags')

    def status(self, merged):
        write(self.root / 'publisher-status.json', json.dumps(dict(
            at=int(time.time()), turns=self.turns, rebuilds=self.rebuilds, last_merges=merged,
            last_push_seconds=self.pushes[-1][1], checks_cached=len(self.checks), lane_merges=self.lane_merges,
            admission_beats=self.heartbeat.beats, admission_failures=self.heartbeat.failures)) + '\n')

    def hand_off_credit(self):
        """Credit runs beside the next turn (writer_credit.py claims with skip locked; the dispatcher runs it too)."""
        if self.credit is not None:
            self.credit()
            return
        if self.credit_process is not None and self.credit_process.poll() is None:
            return
        tool = Path(__file__).resolve().with_name('writer_credit.py')
        self.credit_process = subprocess.Popen(['timeout', '-k', '3', '130', sys.executable, '-I', str(tool),
                                                str(self.root)], stdin=subprocess.DEVNULL)


@contextmanager
def publication_attempt(root):
    flag = root / 'writer-block-main'
    flag.touch()
    try:
        yield
    finally:
        # A lost SQL reply may have staged the attempt. Check while still
        # holding the writer lock before opening ordinary publication.
        if not current_plan():
            flag.unlink()


def replace_locked_checkout(root, repo, deadline):
    # This publisher is synchronous and owns its checkout. A leftover lock
    # between ticks may still belong to a Git child. Leave that copy intact.
    marker = repo.parent / 'fetch-lock-seen'
    if marker.exists():
        return False
    lock = next((name for name in ('shallow.lock', 'index.lock') if (repo / '.git' / name).exists()), None)
    if not lock:
        return False
    plan = current_plan()
    if not plan and not control(root, deadline):
        return False
    if plan:
        (root / 'writer-block-main').touch()
    admission(root)
    marker.touch()
    print(f'durable writer: private Git {lock} persisted between ticks; restarting publisher', flush=True)
    return True


if __name__ == '__main__':
    root, order_dir, repo, github_repo, deadline = sys.argv[1:]
    root, repo = Path(root), Path(repo)
    # Mirror recovery owns the same checkout and confirmation DB even when
    # publication control expired. step() closes admission and drains it.
    if writer_mirror.enabled() or publisher_control(root, int(deadline)):
        workers = os.environ.get('OMA_PUBLISHER_PREPARE_WORKERS', '4')
        # One psql session for the whole loop and the admission thread (writer_admission.persistent; a lost reply
        # drops the session and the next call reconnects). writer_credit.py runs as its own process.
        with writer_admission.persistent():
            SolePublisher(root, Path(order_dir), repo, github_repo, int(deadline),
                          None if writer_mirror.enabled() else
                          lambda members: publication_guard.github_state(github_repo, members, allow_missing=True),
                          pool=PreparePool(repo, int(workers) if workers.isdigit() else 4,
                                           id_cache=repo.parent / 'oma-lint-ids')).run()
        sys.exit(0)
    write(root / 'writer-selection.json', json.dumps(dict(at=int(time.time()), rows=[])) + '\n')
    publisher = Publisher(root, Path(order_dir), repo, github_repo, int(deadline), Path('/tmp/oma-git-merge-main.lock'),
                          lambda members: publication_guard.github_state(github_repo, members, allow_missing=True),
                          pacing_ready, lambda *args: locked_transport(repo, *args))
    while time.time() < publisher.deadline:
        try:
            if replace_locked_checkout(root, repo, publisher.deadline):
                break
            publisher.tick()
        except subprocess.TimeoutExpired as error:
            (root / 'writer-publisher-ready').unlink(missing_ok=True)
            # Report only known verbs. Commands and remote URLs may contain credentials.
            verbs = ('switch', 'status', 'fetch', 'ls-remote', 'cat-file', 'ls-tree', 'diff', 'log', 'push')
            verb = next((v for v in verbs if isinstance(error.cmd, (list, tuple)) and v in error.cmd), 'subprocess')
            print(f'durable writer deferred (timeout: {verb} after {error.timeout}s)', flush=True)
        except (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError) as error:
            (root / 'writer-publisher-ready').unlink(missing_ok=True)
            print(f'durable writer deferred ({type(error).__name__})', flush=True)
        if (root / 'writer-stop').exists():
            break
        # PB3 cut-over: once drained, exit so the dispatcher restarts this process as the sole publisher.
        if publisher_control(root, publisher.deadline) and publisher.owner is None and not current_plan():
            break
        time.sleep(5)
