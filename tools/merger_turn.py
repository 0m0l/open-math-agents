"""Inspect the leases of earlier reviews and preserve in-flight rows in checkpoints."""
import fcntl
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import NamedTuple


def checked_problem(handle):
    # The dispatcher pins the batch verdict consumed by this lease. Older
    # runners leave the file empty. An unreadable or incomplete copy proves nothing.
    try:
        raw = handle.read(16385)
        record = json.loads(raw) if 0 < len(raw) <= 16384 else None
    except (OSError, ValueError, RecursionError):
        return ''
    if isinstance(record, dict) and record.get('verdict') == 'accepted':
        problem = record.get('problem')
        if isinstance(problem, str) and re.fullmatch(r"[A-Za-z0-9_.'-]{1,255}", problem):
            return problem
    return ''


def different_problem(problem, path):
    return bool(problem) and path.rsplit('/', 1)[-1] != problem + '.lean'


def blocker(lease, path):
    try:
        other = Path(str(lease) + ".path").read_text().strip()
    except FileNotFoundError:
        other = ""
    if other and other != path:
        return None
    try:
        with lease.open("rb") as handle:
            try:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                if not other and different_problem(checked_problem(handle), path):
                    return None
                return "same" if other else "unknown"
    except FileNotFoundError:
        pass
    return None


def order_wait_limit():
    # Bounded (9 Dec, run 48233427890): one earlier worker stuck before it published its path (a GitHub read that
    # hangs) held every later worker until all of them hit the 1200 s worker timeout together (exit 124 bursts at
    # 06:56, 08:51, 09:52 and 10:24Z; no merger push for 14-41 minutes each). Past the limit this worker gives up
    # its turn without a verdict (exit 75: the row is retried later), so the filing order is never broken and the
    # slot is free again. 0 waits without limit, as before.
    raw = os.environ.get("MERGER_ORDER_WAIT", "300")
    return int(raw) if re.fullmatch(r"[0-9]{1,5}", raw) else 300


def wait_for_turn(mode, ticket, path):
    # A subsequently admitted worker can only have a higher sequence number.
    earlier = [p for p in ticket.parent.glob("*.lock") if p.name < ticket.name]
    encountered = set()
    limit = order_wait_limit()
    deadline = time.monotonic() + limit
    while earlier:
        blocked = [(p, blocker(p, path)) for p in earlier]
        earlier = [p for p, reason in blocked if reason]
        encountered.update(reason for _, reason in blocked if reason)
        if mode == "observe" or not earlier:
            break
        if limit and time.monotonic() >= deadline:
            print(f"filing order: still waiting after {limit}s for {len(earlier)} earlier review(s); retried later",
                  file=sys.stderr)
            sys.exit(75)
        time.sleep(0.1)
    print("same" if "same" in encountered else "unknown" if encountered else "clear")


def saved_rows(directory):
    rows = {}
    for item in sorted(directory.glob("[!.]*")):
        try:
            row = item.read_bytes().rstrip(b"\n")
        except FileNotFoundError:
            continue
        fields = row.split(b"\t")
        if len(fields) < 7 or item.name.encode() != fields[0] + b"." + fields[2]:
            raise ValueError("invalid saved review row")
        rows[item.name.encode()] = row
    return rows


def saved_writer_turns(directory):
    for item in sorted(directory.iterdir()) if directory.is_dir() else ():
        if item.name.endswith('.tmp'):
            continue
        try:
            data = item.read_text()
        except FileNotFoundError:
            continue
        if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]*', item.name):
            raise ValueError('invalid saved writer turn name')
        match = re.fullmatch(r"([1-9][0-9]{0,8})\t((?:proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean)\n", data)
        if not match:
            raise ValueError('invalid saved writer turn')
        yield item.name, int(match[1]), match[2]


class WriterTurn(NamedTuple):
    number: int
    path: str
    key: str = ''
    head: str = ''
    source: str = ''
    problem: str = ''


def writer_blockers(root, order_directory, waiting):
    """Read live and recovered ordinary reviews before a publisher push."""
    turns = {key: (number, path) for key, number, path in saved_writer_turns(root / 'writer-turns')}
    pending_runs = {f"{fields[0]}.{fields[2]}" for item in waiting
                    if (fields := item['queue_row'].split('\t'))}
    paths = {key: WriterTurn(*turn, key, source='handoff') for key, turn in turns.items() if key not in pending_runs}
    resolved = set(pending_runs)
    for lease in order_directory.glob('*.lock'):
        try:
            key = Path(str(lease) + '.row').read_text().strip()
            if key not in pending_runs:
                path = Path(str(lease) + '.path')
                if path.is_file():
                    known = path.read_text().strip()
                    if known == 'none':
                        resolved.add(key)
                        continue
                else:
                    known = turns.get(key, (0, ''))[1]
                number = root / 'review-rows' / '.pr' / key
                pr = int(number.read_text()) if number.is_file() else turns.get(key, (0, ''))[0]
                problem = ''
                if not known:
                    with lease.open('rb') as handle:
                        problem = checked_problem(handle)
                paths[key] = WriterTurn(pr, known, key, source='live', problem=problem)
                resolved.add(key)
        except FileNotFoundError:
            if lease.exists():
                paths[lease.name] = WriterTurn(0, '', lease.name, source='live')
    for raw_key, row in saved_rows(root / 'review-rows').items():
        key = raw_key.decode('ascii')
        turn = paths.get(key)
        if key in pending_runs or (turn is None and key in resolved) or (turn and turn.path):
            continue
        fields = row.decode('utf-8').split('\t')
        if turn is None and fields[5] == 'success':
            number = root / 'review-rows' / '.pr' / key
            try:
                pr = int(number.read_text())
            except FileNotFoundError:
                title = re.fullmatch(r'(?:batch|check-proof) #([1-9][0-9]{0,8})', fields[6])
                pr = int(title[1]) if title else 0
            turn = WriterTurn(pr, '', key, source='saved')
        # The worker checks this exact head before it can write. Keep a live
        # lease with an unknown PR number conservative about its filing order.
        if turn is not None:
            head = fields[1] if re.fullmatch('[0-9a-f]{40}', fields[1]) else ''
            paths[key] = turn._replace(head=head)
    return list(paths.values())


def first_writer_blocker(turns, number, path, presence, *, use_checked_problem=True):
    for turn in turns:
        if turn.number and turn.number >= number:
            continue
        if turn.path == path:
            return turn
        if not turn.path and presence.get((turn.head, path)) is not False:
            if not use_checked_problem or not different_problem(turn.problem, path):
                return turn
    return None


def writer_turn_clear(turns, number, path, presence=None):
    return first_writer_blocker(turns, number, path, presence or {}) is None


def restore_writer_turns(source, directory):
    records = [line.split('\t') for line in source.read_text().splitlines()]
    if not records:
        return
    directory.mkdir(exist_ok=True)
    for key, number, path in records:
        if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]*', key):
            raise ValueError('invalid saved writer turn name')
        (directory / key).write_text(f'{number}\t{path}\n')
    list(saved_writer_turns(directory))


def current_heads(numbers):
    """One bounded batch read per 50 refusals, outside the review and checkpoint locks."""
    result = {}
    deadline = time.monotonic() + 6
    for start in range(0, len(numbers), 50):
        batch = numbers[start:start + 50]
        remaining = deadline - time.monotonic()
        if remaining < .25:
            break
        fields = ' '.join(f'p{n}:pullRequest(number:{int(n)}){{state headRefOid}}' for n in batch)
        query = 'query($o:String!,$r:String!){repository(owner:$o,name:$r){' + fields + '}}'
        try:
            owner, repo = os.environ['REPO'].split('/')
            reply = subprocess.run(['bash', '-c', 'gh "$@"', '_', 'api', 'graphql', '-f', 'query=' + query,
                                    '-f', 'o=' + owner, '-f', 'r=' + repo],
                                   capture_output=True, timeout=remaining, check=True)
            data = json.loads(reply.stdout)['data']['repository']
            for n in batch:
                pr = data.get('p' + n)
                if pr and pr['state'] in ('OPEN', 'MERGED', 'CLOSED') and re.fullmatch('[a-f0-9]{40}', pr['headRefOid']):
                    result[n] = pr['headRefOid'] if pr['state'] == 'OPEN' else None
        except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.SubprocessError):
            break  # Keep unresolved notices in the checkpoint for the next pass.
    return result


def save_notices(root, snapshot):
    """Only publish decisions whose receipt made this snapshot, even during a concurrent finish."""
    done = (snapshot / 'done.list').read_text().splitlines()
    rejected = set((snapshot / 'rejected.txt').read_text().splitlines())
    with (snapshot / 'notices.jsonl').open('wb') as out, (snapshot / 'rejected.txt').open('a') as refusals:
        notices = []
        for name in done:
            if not name.startswith('pr.'):
                continue
            receipt = root / 'done' / name
            try:
                if not receipt.stat().st_size:
                    continue
                data = receipt.read_bytes()
            except FileNotFoundError:  # explicit redo
                continue
            if not data:  # notification delivered during this scan
                continue
            item = json.loads(data)
            if name != f"pr.{item['pr']}.{item['head']}":
                raise ValueError('wrong verdict receipt')
            notices.append((item, data))
        heads = current_heads(sorted({item['pr'] for item, _ in notices if item.get('reason')}))
        for item, data in notices:
            if item.get('reason'):
                # Preserve the exact bytes for the dispatcher's compare before acknowledgement.
                if item['pr'] not in heads:
                    out.write(json.dumps({'defer': data.decode()}).encode() + b'\n')
                    continue
                if heads[item['pr']] != item['head']:
                    out.write(json.dumps({'retire': data.decode()}).encode() + b'\n')
                    continue
            if item.get('reason') and item['pr'] not in rejected:
                refusals.write(item['pr'] + '\n')
                rejected.add(item['pr'])
            out.write(data)


def release_notices(root, snapshot, restore):
    """After a successful push or cold restore, release site feedback and queue the comments."""
    site_only = []
    feedback = root / 'feedback.tmp'
    with feedback.open('wb') as queue, (root / 'reasons.jsonl').open('a') as reasons:
        for data in (snapshot / 'notices.jsonl').read_bytes().splitlines(keepends=True):
            item = json.loads(data)
            deferred, retired = 'defer' in item, 'retire' in item
            if deferred or retired:
                data = item['defer' if deferred else 'retire'].encode()
                item = json.loads(data)
            key = f"pr.{item['pr']}.{item['head']}"
            if not re.fullmatch(r'pr\.[1-9][0-9]*\.[0-9a-f]{40}', key):
                raise ValueError('invalid verdict receipt')
            receipt = root / 'done' / key
            if not receipt.exists() or (not restore and receipt.read_bytes() != data):
                continue
            if retired:
                if not restore:
                    site_only.append(receipt)
                continue
            if restore and item.get('body'):
                item['recovered'] = True
                data = json.dumps(item, separators=(',', ':'), ensure_ascii=False).encode() + b'\n'
            if deferred:
                if restore:
                    receipt.write_bytes(data)
                continue
            if item.get('reason'):
                reasons.write(json.dumps(dict(pr=int(item['pr']), head=item['head'], reason=item['reason'])) + '\n')
            if item.get('body'):
                if restore:
                    receipt.write_bytes(data)
                queue.write(data)
            elif not restore:
                site_only.append(receipt)
    rejected = root / 'rejected.tmp'
    rejected.write_bytes((snapshot / 'rejected.txt').read_bytes())
    rejected.replace(root / 'rejected.txt')
    for receipt in site_only:
        if receipt.exists():
            receipt.write_bytes(b'')
    feedback.replace(root / 'feedback.jsonl')


def checkpoint(directory, destination):
    # A worker's run marker is provisional until its attempt returns. Preserve
    # the original row across a crash, along with any terminal PR + head marker.
    rows = saved_rows(directory)
    queue = destination / "queue.tsv"
    queued = queue.read_bytes().splitlines()
    waiting_keys = set(rows)
    turns = directory.parent / 'writer-turns'
    if turns.is_dir():
        # A cold runner can checkpoint again before readmitting the old row.
        # That saved turn is owned by the queued row until then.
        for row in queued:
            fields = row.split(b'\t', 3)
            if len(fields) == 4:
                waiting_keys.add(fields[0] + b'.' + fields[2])
        with (destination / 'writer-turns.tsv').open('w') as checkpoint:
            for key, number, path in saved_writer_turns(turns):
                if key.encode() in waiting_keys:
                    checkpoint.write(f'{key}\t{number}\t{path}\n')
    if not rows:
        return
    queued_rows = set(queued)
    missing = [r for r in rows.values() if r not in queued_rows]
    if missing:
        queue.write_bytes(b"\n".join(missing + queued) + b"\n")
    done = destination / "done.list"
    done.write_bytes(b"".join(line for line in done.read_bytes().splitlines(keepends=True)
                             if line.rstrip(b"\n") not in rows))


# A review that keeps failing before a decision (9 Dec: 9 pull requests, about 9% of slot time, each retried every
# ~2 minutes for hours) backs off. The merger counts a failure when it reaps a worker that failed on its own account
# (tools/merger_loop.sh note_review_failure: not a filing-order or writer-turn deferral, not a deferred group push) and
# writes "<count> <epoch>" to review-rows/.fails/<row>. The first MERGER_RETRY_FREE (3) retries keep the usual 120 s,
# then the wait after that failure doubles up to MERGER_RETRY_MAX seconds. Never dropped: a long GitHub outage must
# not lose a verdict. A row that holds a writer turn (writer-turns/<row>) keeps 120 s: younger reviews of its file
# wait behind it. The count goes with the row.
def _env_int(name, default, low, high):
    try:
        value = int(os.environ.get(name, default))
    except ValueError:
        return default
    return min(max(value, low), high)


def batch(row):
    fields = row.split(b"\t")
    return len(fields) == 8 and fields[7] == b"batch"


def failures(directory, name):
    try:
        count, at = (directory / ".fails" / name).read_text().split()
        return int(count), int(at)
    except (FileNotFoundError, ValueError):
        return 0, 0


def backoff_ready(root, directory, name, row, now):
    # 16 Dec: a review whose REST file list decided nothing waits, batch rows included (verdict_one.sh restnoverdict)
    try:
        if now - (directory / ".restwait" / name).stat().st_mtime < _env_int("MERGER_REST_WAIT", 600, 60, 86400):
            return False
    except FileNotFoundError:
        pass
    if batch(row) or (root / "writer-turns" / name).exists():
        return True
    count, at = failures(directory, name)
    free = _env_int("MERGER_RETRY_FREE", 3, 0, 100)
    if count < free:
        return True
    cap = _env_int("MERGER_RETRY_MAX", 3600, 120, 86400)
    return now - at >= min(120 * 2 ** min(count - free + 1, 16), cap)


def prune_failures(directory):
    wait = directory / ".restwait"
    if wait.is_dir():
        for item in wait.iterdir():
            if not (directory / item.name).exists():
                item.unlink(missing_ok=True)
    folder = directory / ".fails"
    if not folder.is_dir():
        return
    for item in folder.iterdir():
        if not item.name.startswith(".") and not (directory / item.name).exists():
            item.unlink(missing_ok=True)


def recover(root, now, active):
    # A row outlives a killed worker. Feed it back through the ordinary spool.
    # Keep the row until an attempt finishes; a crash at any point can replay it.
    directory = root / "review-rows"
    eligible = []
    pending = set()
    if os.environ.get('OMA_DEDICATED_WRITER_STORE') == '1':
        pending = {line.split('\t', 1)[1] for line in (root / 'writer-pending.tsv').read_text().splitlines()}
    for key, row in saved_rows(directory).items():
        name = key.decode("ascii")
        if name in active or name in pending:
            continue
        item = directory / name
        # The run title is a scheduling hint. Only the worker that resolves the
        # trusted PR number acknowledges the row, including on an already-done head.
        try:
            modified = item.stat().st_mtime
        except FileNotFoundError:
            continue
        if now - modified >= 120 and backoff_ready(root, directory, name, row, now):
            eligible.append((modified, name, row))
    prune_failures(directory)

    def respool(name, row):
        try:
            os.utime(directory / name, None)
        except FileNotFoundError:
            return False
        with tempfile.NamedTemporaryFile(dir=root / "spool", prefix=".retry-", delete=False) as staged:
            staged.write(row + b"\n")
        (root / "done" / name).unlink(missing_ok=True)
        os.replace(staged.name, root / "spool" / ("c." + Path(staged.name).name[1:]))
        return True

    # A saved batch row whose trusted verdict file has arrived since (a historical reload) goes back first and outside
    # the allowance below, 64 per sweep at most: at 8 a minute, 2,000 waiting rows took longer to come round than a
    # runner lives, and a cold runner has to reload the files again (30 Nov).
    def hydrated(row):
        fields = row.split(b"\t")
        return (len(fields) == 8 and fields[7] == b"batch"
                and re.fullmatch(rb"b[1-9][0-9]*-[0-9a-f]{12}(?:-r[1-9][0-9]*)?", fields[0]) is not None
                and (root / "batch" / fields[0].decode("ascii") / "verdict.json").is_file())
    ready = [item for item in sorted(eligible) if hydrated(item[2])][:64]
    for _, name, row in ready:
        respool(name, row)
    sent = {name for _, name, _ in ready}

    # Repeated failures at the beginning of the directory can fill every sweep. Rotate the bounded
    # retry allowance by last attempt; normal dispatch still sorts the spool.
    # A batch row still waiting for its verdict file can only be acknowledged, released or dropped by its worker; it
    # returns through the lane above once the file arrives. Such rows and the other failed reviews (a 502 on the PR
    # read, a timed-out merge) rotate through 8 retries each: sharing 8 a minute with 1,200 saved batch rows, a review
    # of an accepted proof of 29 Nov that failed once waited about 2.5 hours for its next try (30 Nov).
    rest = sorted(item for item in eligible if item[1] not in sent)
    for waiting in (False, True):
        attempts = 0
        for _, name, row in rest:
            if batch(row) != waiting or not respool(name, row):
                continue
            attempts += 1
            if attempts == 8:
                break


if __name__ == "__main__":
    if sys.argv[1] == "checkpoint":
        checkpoint(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] == 'save-notices':
        save_notices(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] in ('restore-notices', 'release-notices'):
        release_notices(Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[1] == 'restore-notices')
    elif sys.argv[1] == 'restore-writer':
        restore_writer_turns(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] == 'writer':
        directory, number, path = sys.argv[2:]
        sys.exit(any(older < int(number) and file == path
                     for _, older, file in saved_writer_turns(Path(directory))))
    elif sys.argv[1] == "recover":
        recover(Path(sys.argv[2]), int(sys.argv[3]), set(sys.argv[4:]))
    elif sys.argv[1] in ("observe", "use", "settle"):
        wait_for_turn(sys.argv[1], Path(sys.argv[2]), sys.argv[3])
    else:
        raise SystemExit("unknown operation")
