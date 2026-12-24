"""Inspect the leases of earlier reviews and preserve in-flight rows in checkpoints."""
import fcntl
import glob
import json
import os
import re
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
            data = item.read_text(encoding='utf-8')
        except FileNotFoundError:
            continue
        if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]*', item.name):
            raise ValueError('invalid saved writer turn name')
        match = re.fullmatch(r"([1-9][0-9]{0,8})\t((?:proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean)\n", data)
        if not match:
            raise ValueError('invalid saved writer turn')
        yield item.name, int(match[1]), match[2]


# A file turn holds the younger reviews of its file for MERGER_KEEP_TURN_MAX seconds (2700: 45 minutes) after it was first
# saved, however often its review fails and saves it again (23 Dec: verdict_one.sh intake_keep_turn saves it on every
# failed exit; one row that can never be read must not hold its file for ever). review-rows/.since/turn.<row> has that
# first time, kept while the row (in review-rows/ or still in the queue) or its turn is there. A checkpoint carries it in
# done.list ("since.turn.<time>.<row>": old and new versions restore any name there), and the next runner's first sweep
# takes it back. Past the limit the turn holds nobody and the next sweep (each minute) removes the turn file, so they do
# not pile up; its row stays and is reviewed as any other, and a turn it saves again counts from the same first time. A
# review held at its own head by the land audit's stop (done/landhold.<pr>.<head>) keeps its place, and its turn, without
# a limit, as before. Off: "off" in .github/merger-keep-turn on main (read from the runner's base): a turn is saved where
# it was before, and one saved from then on has no limit. A turn that has its first time already keeps the limit (a
# version without the limit, after a revert, would hold its file until the row settles: switch off first, revert 45
# minutes later).
SINCE = re.compile(r"since\.(turn|open)\.([1-9][0-9]{9})\.([A-Za-z0-9][A-Za-z0-9_.-]*)")


def control(root, name):
    """The words of a control file of the runner's base; none when it is not there or cannot be read."""
    try:
        return (root / "base/.github" / name).read_text(encoding="utf-8").split("\n", 1)[0].lower().split()
    except (OSError, ValueError):
        return []


def keep_turn_max(root, key=""):
    """How long a file turn holds its file (key: this row's turn); None when this is switched off, and was when it was saved."""
    if (control(root, "merger-keep-turn") or ["on"])[0].startswith("off") and not (
            key and (root / "review-rows/.since" / f"turn.{key}").exists()):
        return None
    return _env_int("MERGER_KEEP_TURN_MAX", 2700, 300, 86400)


def first_time(root, kind, key, default):
    """When this row first had a turn ("turn") or first waited for an older open pull request ("open")."""
    record = root / "review-rows/.since" / f"{kind}.{key}"
    try:
        return int(record.read_text())
    except (OSError, ValueError):
        pass
    try:
        record.parent.parent.mkdir(exist_ok=True)
        replace_text(record, f"{int(default)}\n")
    except OSError:
        pass   # (counted from the default again next time)
    return int(default)


def audit_held(root, key, number, marks):
    """The land audit's stop holds this row at its own head (names asked one by one: done/ has 600,000)."""
    try:
        head = (root / "review-rows" / key).read_text(encoding="utf-8").split("\t", 2)[1]
        return (root / "done" / f"landhold.{number}.{head}").exists()
    except (OSError, ValueError, IndexError):
        # After a hand-over its row is still in the queue: its name has the head, and its mark came with done.list, which
        # restore_first_times lists once (a mark made here has its row in review-rows/).
        short = re.fullmatch(r"b[1-9][0-9]*-([0-9a-f]{12})(?:-r[1-9][0-9]*)?[.]3", key)
        if not short:
            return False
        try:
            if not marks:   # (read once for all of them)
                names = (root / "review-rows/.since/.landhold").read_text(encoding="utf-8").splitlines()
                marks.append({name[:-29]: name.replace(" ", "") for name in names})   # (cut in two: grep -r <head> finds rows only)
        except (OSError, ValueError):
            return True   # (not listed yet: it keeps its place until the first sweep)
        name = marks[0].get(f"landhold.{number}.{short[1]}")
        return name is not None and (root / "done" / name).exists()


def holding_turns(folder, now, file=None):
    """The saved file turns that still hold their file (file: only this one's)."""
    root, marks = folder.parent, []
    general = keep_turn_max(root)
    for key, number, path in saved_writer_turns(folder):
        if file is not None and path != file:
            continue
        limit = keep_turn_max(root, key) if general is None else general
        if limit is not None:
            saved = turn_time(folder / key) // 10**9 or now
            if now - first_time(root, "turn", key, saved) >= limit and not audit_held(root, key, number, marks):
                continue
        yield key, number, path


def sweep_turns(root, now, active=()):
    """Each sweep: every saved turn has its first time (a later "off" keeps its limit), and the ended ones go."""
    folder, on = root / "writer-turns", keep_turn_max(root) is not None
    listed = [key for key, *_ in saved_writer_turns(folder)]   # (first: one saved after this is not among the ended)
    holding = {key for key, *_ in holding_turns(folder, now)}
    if on and os.environ.get("OMA_DEDICATED_WRITER_STORE") == "1":
        return   # (the decision store's publisher and its teardown check read these files: they stay)
    for key in listed:
        if key in holding or key in active:   # (in a slot: its review may be saving it now for a land audit hold)
            continue
        # (a row that waits outside a slot for an older review is found by its turn: its own wait is bounded, then it goes)
        mark = same_file_mark(root / "review-rows", key) if on else None
        if mark is None or mark[2] != "wait":
            (folder / key).unlink(missing_ok=True)


def restore_first_times(root):
    """A new runner's first sweep: the times its predecessor's checkpoint left in done/, and the names of its land audit
    marks (hundreds of thousands of names: listed once in a runner's life, .landhold is written last)."""
    folder = root / "review-rows/.since"
    if (folder / ".landhold").exists():
        return
    marks = []
    for name in os.listdir(root / "done") if (root / "done").is_dir() else ():
        if re.fullmatch(r"landhold\.[1-9][0-9]{0,8}\.[0-9a-f]{40}", name):
            marks.append(name)
        elif match := SINCE.fullmatch(name):
            record, at = folder / f"{match[1]}.{match[3]}", int(match[2])
            try:
                at = min(at, int(record.read_text()))
            except (OSError, ValueError):
                pass
            replace_text(record, f"{at}\n")
            (root / "done" / name).unlink(missing_ok=True)
    replace_text(folder / ".landhold", "".join(f"{name[:-28]} {name[-28:]}\n" for name in marks))


def queued_keys(root):
    """The rows still in the queue, as the dispatcher last wrote it (after a hand-over they are not in review-rows/ yet)."""
    try:
        rows = (root / "queue.tsv").read_bytes().splitlines()
    except FileNotFoundError:
        return set()
    return {(fields[0] + b"." + fields[2]).decode("ascii", "replace")
            for row in rows if len(fields := row.split(b"\t", 3)) == 4}


def prune_first_times(root):
    folder, queued = root / "review-rows/.since", queued_keys(root)
    for item in folder.iterdir() if folder.is_dir() else ():
        key = item.name.partition(".")[2]
        if not item.name.startswith(".") and not (key in queued or (root / "review-rows" / key).exists() or
                                                  (root / "writer-turns" / key).exists()):
            item.unlink(missing_ok=True)


def tend_turns(root, now, active=()):
    """The sweep's part for the file turns; a second sweep at the same time leaves it to the first."""
    folder = root / "review-rows/.since"
    folder.mkdir(parents=True, exist_ok=True)
    with (folder / ".sweep").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return
        restore_first_times(root)
        prune_first_times(root)
        sweep_turns(root, now, active)


# The oldest pull request for a file goes first, also while it has no accepted check yet (23 Dec, 10:40-13:40Z: 13 of 540
# merges passed an older open pull request of another author whose check had not ended; the filing order above knows
# only reviews). Before its review goes on, a younger one looks for such a pull request in the list of open ones that
# this runner publishes to the site every 15 minutes (pending-publish.*/open_states.json, the list GET
# /api/pending?view=earliest answers from, with the same rules: lib/earliest-pr.ts): proofs, statements and reductions
# alike, on this disk, no GitHub call. Found: the row waits outside a slot, as for an older review of its file (step_back),
# until the older one is decided, gone from the list or rejected, or until its own limit, counted once in the row's life:
# the first number of the control file (minutes, 15) when the older one's check is running or waits for its verdict,
# the second (30) for one with no check. Nothing is decided, no check is skipped. Off unless .github/merger-oldest-first
# on main (the runner's base) begins with "on"; .github/merger-same-file off stops it too. No list, one that cannot be
# read or one older than 45 minutes: nobody waits.
# No deadlock: a row waits only for a lower number with the same file, so an oldest one never waits.
KIND_DIR = {"proof": "proofs", "disproof": "proofs", "step": "proofs", "statement": "statements", "reduction": "reductions"}


def oldest_first(root):
    """(seconds while the older one is being checked, seconds when it has no check), or None when it is off."""
    words = control(root, "merger-oldest-first")
    if not words or words[0] != "on":
        return None
    minutes = [int(word) if re.fullmatch(r"[0-9]{1,3}", word) else None for word in words[1:3]] + [None, None]
    return tuple(60 * (default if value is None else min(value, 360)) for value, default in zip(minutes, (15, 30)))


def open_list(root, now):
    """{problem id: rows} of the open pull requests last published; None when that is not known."""
    best = (0, None)
    for name in glob.glob(f"{glob.escape(str(root))}/pending-publish.*/open_states.json"):
        try:
            best = max(best, (os.stat(name).st_mtime, name))
        except OSError:
            continue
    if best[1] is None or now - best[0] > 2700:
        return None
    try:
        rows, decided, found = json.loads(Path(best[1]).read_bytes()), set(), {}
        try:   # (decided here since the list was made: "<time> <pull request>" lines)
            with (root / "verdicts.log").open() as log:
                decided = {int(line.split()[1]) for line in log if re.fullmatch(r"[0-9]+ [0-9]+\n", line)}
        except FileNotFoundError:
            pass
        for row in rows:
            if type(row["pr"]) is not int:
                return None
            if row.get("st") != "rejected" and row["pr"] not in decided:
                found.setdefault(str(row["id"]).lower(), []).append(row)
        return found
    except (OSError, ValueError, TypeError, KeyError, AttributeError):
        return None


def older_open(listed, number, path, author):
    """The oldest open pull request of another author with this file: (number, being checked), or None."""
    folder, _, name = path.partition("/")
    best = None
    for row in listed.get(name[:-5].lower(), []):
        by, kind = str(row.get("by") or "").lower(), KIND_DIR.get(row.get("kind"))
        if (not by or by == author.lower() or row["pr"] >= number or (best and best[0] < row["pr"]) or
                (row["f"] != path if isinstance(row.get("f"), str) else kind is not None and kind != folder)):
            continue
        best = row["pr"], row.get("st") in ("checking", "verdict")
    return best


def waits_for_older(root, name, number, path, author, now, listed):
    """True: the row waits for an older open pull request. A list that cannot be read keeps a row that waits already."""
    limits = oldest_first(root)
    if limits is None or not author:
        return False
    record = root / "review-rows/.since" / f"open.{name}"
    if listed is None:
        return record.exists() and now - first_time(root, "open", name, now) < limits[0]
    older = older_open(listed, number, path, author)
    return older is not None and now - first_time(root, "open", name, now) < limits[0 if older[1] else 1]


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
    records = [line.split('\t') for line in source.read_text(encoding='utf-8').splitlines()]
    if not records:
        return
    directory.mkdir(exist_ok=True)
    for key, number, path in records:
        if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]*', key):
            raise ValueError('invalid saved writer turn name')
        (directory / key).write_text(f'{number}\t{path}\n', encoding='utf-8')
    list(saved_writer_turns(directory))


CREDIT_INTENT = re.compile(
    rb"[1-9][0-9]{0,8}\t[0-9a-f]{40}\t(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]+[.]lean\t[0-9a-f]{40}\n"
)


def restore_credit_intents(source, directory):
    directory.mkdir(parents=True, exist_ok=True)
    for line in source.read_bytes().splitlines(keepends=True):
        key, _, evidence = line.partition(b"\t")
        if not re.fullmatch(rb"[A-Za-z0-9][A-Za-z0-9_.-]*", key) or not CREDIT_INTENT.fullmatch(evidence):
            raise ValueError("invalid saved merge credit intent")
        (directory / key.decode("ascii")).write_bytes(evidence)


def checkpoint(directory, destination):
    # A worker's run marker is provisional until its attempt returns. Preserve
    # the original row across a crash, along with any terminal PR + head marker.
    rows = saved_rows(directory)
    queue = destination / "queue.tsv"
    queued = queue.read_bytes().splitlines()
    waiting_keys = set(rows)
    # A cold runner can checkpoint again before readmitting a saved review.
    for row in queued:
        fields = row.split(b'\t', 3)
        if len(fields) == 4:
            waiting_keys.add(fields[0] + b'.' + fields[2])
    intents = directory / '.credit'
    if intents.is_dir():
        with (destination / 'credit-intents.tsv').open('wb') as credit:
            for intent in intents.iterdir():
                key = intent.name.encode()
                if key not in waiting_keys:
                    continue
                evidence = intent.read_bytes()
                if not CREDIT_INTENT.fullmatch(evidence):
                    raise ValueError("invalid merge credit intent")
                credit.write(key + b'\t' + evidence)
    turns = directory.parent / 'writer-turns'
    if turns.is_dir():
        with (destination / 'writer-turns.tsv').open('w', encoding='utf-8') as checkpoint:
            for key, number, path in saved_writer_turns(turns):
                if key.encode() in waiting_keys:
                    checkpoint.write(f'{key}\t{number}\t{path}\n')
    times = directory / '.since'
    if times.is_dir():
        with (destination / 'done.list').open('a', encoding='utf-8') as listed:
            for item in sorted(times.iterdir()):
                kind, _, key = item.name.partition('.')
                if key.encode() not in waiting_keys:
                    continue
                try:
                    name = f'since.{kind}.{int(item.read_text())}.{key}'
                except (OSError, ValueError):
                    continue
                if SINCE.fullmatch(name):
                    listed.write(name + '\n')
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
    if batch(row):
        return True
    turn = turn_time(root / "writer-turns" / name)
    if turn:   # (past its limit it holds nobody: the ordinary back-off)
        limit = keep_turn_max(root, name)
        if limit is None or now - first_time(root, "turn", name, turn // 10**9) < limit:
            return True
    count, at = failures(directory, name)
    free = _env_int("MERGER_RETRY_FREE", 3, 0, 100)
    if count < free:
        return True
    cap = _env_int("MERGER_RETRY_MAX", 3600, 120, 86400)
    return now - at >= min(120 * 2 ** min(count - free + 1, 16), cap)


def prune_failures(directory):
    for wait in (directory / ".restwait", directory / ".samefile", directory / ".openby"):
        if wait.is_dir():
            for item in wait.iterdir():
                if not item.name.startswith(".") and not (directory / item.name).exists():
                    item.unlink(missing_ok=True)
    folder = directory / ".fails"
    if not folder.is_dir():
        return
    for item in folder.iterdir():
        if not item.name.startswith(".") and not (directory / item.name).exists():
            item.unlink(missing_ok=True)


# One file under review at a time (23 Dec, 06:58-07:58Z: 130 reviews waited in their slot, about 2 minutes each, for an
# earlier review of the same file, and 108 of them then found it landed). A review that learns, right after its file is
# known, that an older pull request's review of that file is running (or keeps its file turn) gives its slot back: its
# row stays, its file turn is saved, and review-rows/.samefile/<row> holds "<since> <own> <state> <at> <turn>": own 1 when
# the turn is saved here (turn: that file's mtime in ns), state wait, back (queued again) or on (its review went on).
# recover() queues the row again, once, at its first sweep with no review of the file running and no older turn left.
# Nothing is decided here: the review then runs as usual.
# - Oldest first: the turn stays until the row settles, so a younger pull request cannot pass while the row is queued,
#   under review, or waiting for a retry. An older one that comes second never steps back.
# - A row that comes back undecided is retried as any other that holds a turn (120 s, .restwait, the allowance). Once
#   MERGER_SAME_FILE_MAX has passed since it first waited, it loses the mark. Its turn ends at its own limit
#   (holding_turns); with that switched off it goes here if it is still the one saved here. Then .fails counts too.
# - Bounded: after MERGER_SAME_FILE_MAX seconds (900) behind a running review, or MERGER_KEEP_TURN_MAX behind a saved turn,
#   the row goes back whatever holds the file, and that review does not step back. A review that died holds nothing (the kernel frees its lease). Switched off, every waiting row goes back.
def same_file_max():
    return _env_int("MERGER_SAME_FILE_MAX", 900, 60, 7200)


def same_file_on(root):
    try:
        control = (root / "base/.github/merger-same-file").read_text().strip().lower()
    except (OSError, ValueError):
        control = ""
    return os.environ.get("MERGER_SAME_FILE", "1") == "1" and not control.startswith("off")


def same_file_mark(directory, name):
    try:
        since, own, state, at, turn = (directory / ".samefile" / name).read_text().split()
        return int(since), own == "1", state, int(at), int(turn)
    except (OSError, ValueError):
        return None


def replace_text(target, text):   # (names no reader of these folders takes for a row or a turn)
    target.parent.mkdir(exist_ok=True)
    part = target.with_name("." + target.name + ".tmp")
    part.write_text(text, encoding="utf-8")
    os.replace(part, target)


def write_same_file_mark(directory, name, mark):
    replace_text(directory / ".samefile" / name, "%d %d %s %d %d\n" % mark)


def turn_time(turn):
    try:
        return turn.stat().st_mtime_ns
    except FileNotFoundError:
        return 0


def row_number(rows, lease):
    """The pull request a lease reviews, from its saved row's title (a scheduling hint); 0 when it is not known."""
    try:
        key = Path(str(lease) + ".row").read_text().strip()
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", key):
            return 0
        title = (rows / key).read_text(encoding="utf-8").rstrip("\n").split("\t")[6]
    except (OSError, ValueError, IndexError):
        return 0
    match = re.fullmatch(r"(?:batch|check-proof) #([1-9][0-9]{0,8})", title)
    return int(match[1]) if match else 0


def step_back(ticket, path, turn, row, number, now, author=""):
    """True: an older review has this file, the row waits outside a slot. False: the review goes on."""
    rows, name = row.parent, row.name
    root = turn.parent.parent
    mark = same_file_mark(rows, name)
    live = [row_number(rows, lease) for lease in ticket.parent.glob("*.lock")
            if lease.name < ticket.name and blocker(lease, path) == "same"]
    waited = now - mark[0] if mark else 0
    saved = any(key != name and older < number for key, older, _ in holding_turns(turn.parent, now, path))
    # (a saved turn ends by itself, 45 minutes after it was first saved: waited for here, not in a slot every 2 minutes)
    held = all(0 < other < number for other in live) and (
        bool(live or saved) and waited < same_file_max() or saved and waited < (keep_turn_max(root) or 0))
    if not held and not live and oldest_first(root) and author:
        held = waits_for_older(root, name, number, path, author, now, open_list(root, now))
        if held:
            replace_text(rows / ".openby" / name, author + "\n")
    if held and row.is_file():
        since, own, saved = (mark[0], mark[1], mark[4]) if mark else (now, False, 0)
        if not turn_time(turn):   # (the turn first: a mark alone would hold no place)
            replace_text(turn, f"{number}\t{path}\n")
            own, saved = True, turn_time(turn)
        write_same_file_mark(rows, name, (since, own, "wait", now, saved))
        return True
    if mark is not None:   # (its turn stays: no younger review passes while this one runs)
        write_same_file_mark(rows, name, (mark[0], mark[1], "on", now, mark[4]))
    return False


def taken_files(root, now):
    """Files with a review running now, and the saved file turns, read once per sweep."""
    paths = set()
    for lease in root.glob("merger-order.*/*.lock"):
        try:
            path = Path(str(lease) + ".path").read_text().strip()
        except OSError:
            continue
        if path not in paths and blocker(lease, path) == "same":
            paths.add(path)
    return paths, list(saved_writer_turns(root / "writer-turns")), list(holding_turns(root / "writer-turns", now)), (
        open_list(root, now) if oldest_first(root) else None)


def same_file_taken(root, name, taken, waited, now):
    paths, turns, holding, listed = taken
    for key, number, path in turns:
        if key == name:
            saved = any(other != name and older < number and file == path for other, older, file in holding)
            if (path in paths or saved) and waited < same_file_max() or saved and waited < (keep_turn_max(root) or 0):
                return True
            try:
                author = (root / "review-rows/.openby" / name).read_text().strip()
            except (OSError, ValueError):
                return False
            return waits_for_older(root, name, number, path, author, now, listed)
    return False


def same_file_sweep(root, name, mark, now, taken):
    """True: the row waits. False: it goes back to the queue now. None: an ordinary row."""
    directory, (since, own, state, at, saved) = root / "review-rows", mark
    if state == "wait":
        if taken is not None and same_file_taken(root, name, taken, now - since, now):
            return True
        write_same_file_mark(directory, name, (since, own, "back", now, saved))   # (once: the mark is no longer "wait")
        return False
    # Its review started (done/<row> is there) or went on, and the row is here, in no slot: it ended without a decision.
    # It keeps its place (a failed GitHub read must not let a younger one pass), but no longer than the limit.
    ended = state == "on" or (root / "done" / name).exists()
    if (ended and now - since >= same_file_max()) or now - at >= same_file_max():
        turn = root / "writer-turns" / name
        # (its turn has its own limit now, from its first save: holding_turns; without that one it goes here, as before)
        if own and keep_turn_max(root) is None and turn_time(turn) == saved:   # (a turn that the review itself saved since stays, as before)
            turn.unlink(missing_ok=True)
        (directory / ".samefile" / name).unlink(missing_ok=True)
    return None


def recover(root, now, active):
    # A row outlives a killed worker. Feed it back through the ordinary spool.
    # Keep the row until an attempt finishes; a crash at any point can replay it.
    directory = root / "review-rows"
    try:
        tend_turns(root, now, active)
    except (OSError, ValueError) as error:
        print(f"file turns: {type(error).__name__}, their first times were not read", file=sys.stderr)
    eligible = []
    freed = []
    taken = None
    if (directory / ".samefile").is_dir() and same_file_on(root):
        try:
            taken = taken_files(root, now)
        except (OSError, ValueError):
            pass   # nothing can be told: every waiting row goes back to the queue, as when this is switched off
    pending = set()
    if os.environ.get('OMA_DEDICATED_WRITER_STORE') == '1':
        pending = {line.split('\t', 1)[1] for line in (root / 'writer-pending.tsv').read_text().splitlines()}
    for key, row in saved_rows(directory).items():
        name = key.decode("ascii")
        if name in active or name in pending:
            continue
        item = directory / name
        mark = same_file_mark(directory, name)
        waits = same_file_sweep(root, name, mark, now, taken) if mark else None
        if waits is not None:
            if not waits:
                freed.append((name, row))
            continue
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

    # A file that is free again: its next review goes at once, outside the allowance below (once per wait).
    for name, row in freed:
        respool(name, row)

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
    elif sys.argv[1] == 'restore-writer':
        restore_writer_turns(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] == 'restore-credit':
        restore_credit_intents(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] == 'writer':
        directory, number, path = sys.argv[2:]
        sys.exit(any(older < int(number) for _, older, _ in holding_turns(Path(directory), int(time.time()), path)))
    elif sys.argv[1] == "recover":
        recover(Path(sys.argv[2]), int(sys.argv[3]), set(sys.argv[4:]))
    elif sys.argv[1] == "same":   # ticket, file, file turn, saved row, pull request, author: exit 0 when the row steps back
        ticket, path, turn, row, number, *author = sys.argv[2:]
        try:
            sys.exit(0 if step_back(Path(ticket), path, Path(turn), Path(row), int(number), int(time.time()),
                               *author[:1]) else 1)
        except (OSError, ValueError) as error:
            sys.exit(f"same file: {type(error).__name__}, the review goes on")
    elif sys.argv[1] in ("observe", "use", "settle"):
        wait_for_turn(sys.argv[1], Path(sys.argv[2]), sys.argv[3])
    else:
        raise SystemExit("unknown operation")
