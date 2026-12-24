"""Journal a verified grouped push and recover its credit requests."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

REF = 'refs/heads/merger-writer-receipts'
OID = re.compile(r'[0-9a-f]{40}')
NUMBER = re.compile(r'[1-9][0-9]{0,8}')
IDENTITY = ('-c', 'user.name=oma-merger', '-c', 'user.email=oma-merger@users.noreply.github.com')


# C1e: a sole-publisher chain may hold up to MAX_CHAIN members (the control's width, tools/writer_publish.py MAX_WIDTH);
# it is journaled in SEGMENT-member receipts (version 1), which every reader of 60 or fewer members accepts.
MAX_CHAIN = 200
SEGMENT = 32
# How far recover() looks for its cursor: FIRST_DEPTH first (as before), RECOVERY_DEPTH once that whole window lacks it.
FIRST_DEPTH = 512
RECOVERY_DEPTH = 2048


def git(repo, *args, data=None, timeout=25):
    return subprocess.check_output(['git', '-C', repo, *args], input=data, timeout=timeout)


def remote_receipt(repo, timeout=25):
    result = git(repo, 'ls-remote', '--refs', '--heads', 'origin', REF, timeout=timeout).decode('ascii').splitlines()
    if not result:
        return None
    if len(result) == 1:
        oid, ref = result[0].split('\t')
        if OID.fullmatch(oid) and ref == REF:
            return oid
    raise ValueError('invalid remote writer receipt ref')


def read_group(repo, spool, results, main, tip):
    return verify_members(repo, group_members(spool, results), main, tip)


def group_members(spool, results):
    members, seen = [], set()
    for line in results.read_text().splitlines():
        name, status, sha = line.split('\t', 2)
        if status != 'OK':
            continue
        if not re.fullmatch(r'[0-9]+\.[1-9][0-9]{0,8}\.[0-9]+(?:\.handoff)?', name) or not OID.fullmatch(sha):
            raise ValueError('invalid grouped result')
        pr, head, _ = (spool / name).read_text().split('\t', 2)
        if not NUMBER.fullmatch(pr) or pr in seen or not OID.fullmatch(head):
            raise ValueError('invalid or duplicate group member')
        members.append([pr, head, sha])
        seen.add(pr)
    return members


def verify_members(repo, members, main, tip):
    if not OID.fullmatch(main) or not OID.fullmatch(tip) or main == tip:
        raise ValueError('invalid group boundary')
    if not 1 <= len(members) <= 60 or members[-1][2] != tip:
        raise ValueError('group is incomplete')
    ordered = git(repo, 'log', '--stdin', '--no-walk=unsorted', '--format=%H %P',
                  data=('\n'.join(member[2] for member in members) + '\n').encode('ascii'))
    expected = [f'{sha} {parent} {head}' for (_, head, sha), parent in
                zip(members, [main, *(member[2] for member in members[:-1])], strict=True)]
    if ordered.decode('ascii').splitlines() != expected:
        raise ValueError('group has different merge parents')
    return members


def prepare(repo, spool, results, main, tip):
    members = read_group(repo, spool, results, main, tip)
    previous = remote_receipt(repo)
    if previous is not None:
        git(repo, 'fetch', '-q', '--no-tags', '--no-write-fetch-head', '--depth=1', 'origin', REF)
        git(repo, 'cat-file', '-e', previous + '^{commit}')
    print(write_receipt(repo, main, tip, members, previous))


def write_receipt(repo, main, tip, members, previous):
    body = json.dumps(dict(version=1, base=main, tip=tip, members=members), separators=(',', ':'))
    blob = git(repo, 'hash-object', '-w', '--stdin', data=body.encode('ascii')).strip()
    tree = git(repo, 'mktree', data=b'100644 blob ' + blob + b'\tgroup.json\n').decode('ascii').strip()
    parents = ['-p', previous] if previous is not None else []
    return git(repo, *IDENTITY, 'commit-tree', tree, *parents, '-m', 'Merger writer receipt').decode('ascii').strip()


LANES = ('batch', 'site')


def write_lane_receipt(repo, base, tip, lanes, previous, *, push_confirmed_main=None):
    """Journal the sole publisher's [batch]/[site] commits (PB4), after any PR receipts of the same push. Version 2:
    [[lane, ref_key, head, commit], ...]. read_receipt gives no PR credit request for it: lanes credit themselves."""
    if (not OID.fullmatch(base) or not OID.fullmatch(tip) or base == tip or not 1 <= len(lanes) <= 10000
            or any(lane not in LANES or not OID.fullmatch(head) or not OID.fullmatch(sha)
                   for lane, _, head, sha in lanes) or lanes[-1][3] != tip):
        raise ValueError('invalid lane receipt')
    document = dict(version=2, base=base, tip=tip, lanes=lanes)
    if push_confirmed_main is not None:
        if push_confirmed_main != tip:
            raise ValueError('confirmation must name the atomic push tip')
        # Evidence only after this journal reaches the remote receipt ref in
        # the SAME atomic transaction as main. Local plans are not evidence.
        document['push_confirmed_main'] = tip
    body = json.dumps(document, separators=(',', ':'))
    blob = git(repo, 'hash-object', '-w', '--stdin', data=body.encode('utf-8')).strip()
    tree = git(repo, 'mktree', data=b'100644 blob ' + blob + b'\tgroup.json\n').decode('ascii').strip()
    parents = ['-p', previous] if previous is not None else []
    # The message names every landing commit ("Landed: <commit>", one per commit): the lanes' credit sweeps read it
    # from the commits alone (no blob, so a blob-less clone reads it without a fetch per receipt) as the durable
    # record that a [batch]/[site] commit on main is the publisher's, whatever .github/publisher-lanes says now.
    landed = list(dict.fromkeys(sha for _, _, _, sha in lanes))
    message = 'Merger lane receipt\n\n' + ''.join(f'Landed: {sha}\n' for sha in landed)
    return git(repo, *IDENTITY, 'commit-tree', tree, *parents, '-F', '-', data=message.encode('ascii')
               ).decode('ascii').strip()


def prepare_chain(repo, spool, results, main, tip, previous):
    """Prepare compatible receipt segments for one atomic publication."""
    members = group_members(spool, results)
    if not 1 <= len(members) <= MAX_CHAIN or members[-1][2] != tip:
        raise ValueError('publisher group is incomplete')
    for start in range(0, len(members), SEGMENT):
        segment = members[start:start + SEGMENT]
        tip = segment[-1][2]
        verify_members(repo, segment, main, tip)
        previous = write_receipt(repo, main, tip, segment, previous)
        main = tip
    return previous


def read_receipt(repo, commit):
    return parse_receipt(git(repo, 'show', commit + ':group.json'))


def parse_receipt(raw):
    group = json.loads(raw)
    if group['version'] == 2 and OID.fullmatch(group['base']) and OID.fullmatch(group['tip']):
        return []  # [batch]/[site] landings of the sole publisher: their lanes credit them.
    if group['version'] != 1 or not OID.fullmatch(group['base']) or not OID.fullmatch(group['tip']):
        raise ValueError('unknown or invalid group receipt')
    members = group['members']
    if (not 1 <= len(members) <= 60 or members[-1][2] != group['tip']
            or any(not NUMBER.fullmatch(pr) or not OID.fullmatch(head) or not OID.fullmatch(sha)
                   for pr, head, sha in members) or len({member[0] for member in members}) != len(members)):
        raise ValueError('invalid writer receipt members')
    return [' '.join(member) for member in members]


def read_receipts(repo, commits, timeout):
    """C1e round 1: [read_receipt(commit) for commit in commits] from ONE `git cat-file --batch` (a 2048-receipt
    recovery was one `git show` per receipt: too slow for merger_loop.sh's bound, so it was killed before it saved its
    position, every pass). A receipt without group.json refuses the whole read, as git show did."""
    if not commits:
        return []
    out = git(repo, 'cat-file', '--batch', data=''.join(f'{commit}:group.json\n' for commit in commits).encode(),
              timeout=timeout)
    receipts, at = [], 0
    for commit in commits:
        end = out.find(b'\n', at)
        header = out[at:end].split() if end >= 0 else []
        if len(header) != 3 or header[1] != b'blob' or not header[2].isdigit():
            raise ValueError(f'missing writer receipt {commit}')
        size = int(header[2])
        # Round 2: a record cut off (fewer bytes than its header names, or without the newline cat-file ends every
        # record with) refuses the whole read: a truncated receipt must never parse as a shorter one.
        if len(out) < end + 1 + size + 1 or out[end + 1 + size:end + 2 + size] != b'\n':
            raise ValueError(f'truncated writer receipt {commit}')
        receipts.append(parse_receipt(out[end + 1:end + 1 + size]))
        at = end + 1 + size + 1
    if at != len(out):
        raise ValueError('unexpected output after the writer receipts')
    return receipts


def receipt_chain(repo, tip, depth, timeout, deadline=None):
    """deadline (time.monotonic()): each call gets at most what is left of it (round 2), and at most `timeout`."""
    left = (lambda: timeout) if deadline is None else (lambda: time_left(deadline, timeout))
    git(repo, 'fetch', '-q', '--no-tags', '--no-write-fetch-head', f'--depth={depth}', 'origin', REF, timeout=left())
    return git(repo, 'log', '--first-parent', f'--max-count={depth}', '--format=%H', tip,
               timeout=left()).decode('ascii').splitlines()


# C1e round 1: merger_loop.sh bounds `recover` at RECOVER_BOUND seconds; the deep read gets what is left of DEEP_BUDGET.
# Round 2: DEEP_BUDGET is strict: recover() has one deadline (start + DEEP_BUDGET) and every git call it makes gets at
# most what is left of it (and at most its own base timeout, 25 s), so the whole recovery ends inside DEEP_BUDGET and
# the 90 s kill (with flock -w 5 and the interpreter's start) never cuts it between the inbox write and the cursor.
RECOVER_BOUND = 90
DEEP_BUDGET = 75


def time_left(deadline, cap):
    """Seconds a git call may take: what is left before the deadline, never over cap. Nothing left: TimeoutError
    (recovery stops with the cursor where it was, as a killed call did)."""
    left = deadline - time.monotonic()
    if left <= 0.5:
        raise TimeoutError('writer receipt recovery ran out of its budget')
    return min(cap, left)


def recover(repo, credit_inbox, cursor_file, deep=False):
    """deep: allowed to read RECOVERY_DEPTH receipts when the cursor is not inside the first FIRST_DEPTH (merger_loop.sh
    passes it only while .github/merger-writer-receipts is live). Without it (the switch off, in the day after it
    expired; or an older caller) exactly the base's reads: one 512-deep fetch, and the window's end stops recovery."""
    deadline = time.monotonic() + DEEP_BUDGET
    tip = remote_receipt(repo, time_left(deadline, 25))
    try:
        cursor = cursor_file.read_text().strip()
    except FileNotFoundError:
        cursor = None
    if cursor == tip:
        return
    if tip is None:
        raise ValueError('writer receipt ref disappeared')
    if cursor is not None and not OID.fullmatch(cursor):
        raise ValueError('invalid writer receipt cursor')
    # A stale checkpoint must retain its position. Stop if the entire interval
    # cannot be recovered, rather than advancing past unseen credit requests.
    # C1e: 512 receipts first, as before; with `deep`, a full window without the cursor is read again RECOVERY_DEPTH
    # deep (a turn of width 200 writes up to 7 segments and a lane receipt), and only that window's end stops recovery.
    window = FIRST_DEPTH
    chain = receipt_chain(repo, tip, FIRST_DEPTH, 25, deadline)
    if deep and (cursor not in chain if cursor is not None else True) and len(chain) == FIRST_DEPTH:
        window = RECOVERY_DEPTH
        chain = receipt_chain(repo, tip, RECOVERY_DEPTH, DEEP_BUDGET, deadline)
    if cursor is not None:
        chain = chain[:chain.index(cursor)]
    elif len(chain) == window:
        raise ValueError('writer receipt history exceeds the recovery window')
    if not chain:
        raise ValueError('missing receipt history')
    receipts = read_receipts(repo, list(reversed(chain)), time_left(deadline, DEEP_BUDGET))
    pending = dict.fromkeys(record for records in receipts for record in records)
    if pending:
        payload = ('\n'.join(pending) + '\n').encode('ascii')
        # Only recovery writes this inbox, under writer-receipt.lock. Invalidate an
        # interrupted last line before replay: a newline alone would turn stray digits into a bare PR number.
        with credit_inbox.open('a+b', buffering=0) as stream:
            if stream.tell():
                stream.seek(-1, os.SEEK_END)
                if stream.read(1) != b'\n':
                    payload = b'!\n' + payload
            if stream.write(payload) != len(payload):
                raise OSError('incomplete writer receipt append')
            os.fsync(stream.fileno())
    staged = cursor_file.with_suffix('.new')
    with staged.open('w') as stream:
        stream.write(tip + '\n')
        stream.flush()
        os.fsync(stream.fileno())
    staged.replace(cursor_file)
    return len(pending)


if __name__ == '__main__':
    action, repo, *args = sys.argv[1:]
    if action == 'prepare':
        spool, results, main, tip = args
        prepare(repo, Path(spool), Path(results), main, tip)
    elif action == 'confirm':
        sys.exit(remote_receipt(repo) != args[0])
    elif action == 'recover':
        # (recover <repo> <inbox> <cursor> [deep]: merger_loop.sh adds "deep" while the writer-receipts switch is live)
        if len(args) not in (2, 3) or args[2:] not in ([], ['deep']):
            raise SystemExit('recover: <repo> <inbox> <cursor> [deep]')
        inbox, cursor = map(Path, args[:2])
        # Across an in-place reload the old dispatcher may still pass the shared inbox.
        # Both dispatchers retry and snapshot credit_todo.txt, away from credit.sh appenders.
        if inbox.name == 'credit_retry.txt' and str(inbox) == os.environ.get('CREDIT_RETRY_FILE'):
            inbox = inbox.with_name('credit_todo.txt')
        count = recover(repo, inbox, cursor, deep=args[2:] == ['deep'])
        if count:
            print(f'writer receipts: recovered {count} credit requests')
    else:
        raise SystemExit('unknown writer receipt operation')
