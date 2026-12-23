"""Phase C C1d + C1e: the sole publisher widened from 60 to 200 rows per turn, as one change.

Without a database (always):
  * parser agreement: every reader of .github/merger-publisher (tools/writer_publish.py publisher_control, and the
    shell readers merger_spacing.sh merger_publisher_use, git_merge.sh publisher_owns_main, verdict_one.sh's slot check,
    merger_loop.sh publisher_requested, backlog_pass.sh's skip) reads every line of a corpus the same way, a line valid
    before C1e (width 1-60 or none) keeps its meaning, and no reader parses the line by itself;
  * the receipt journal: a 200-member chain is written as 32-member version-1 segments every old reader accepts;
  * landed() and group_receipt.recover() look 512 deep exactly as before, and deeper only past a full 512 window;
  * the timeouts: unchanged up to 60 members or refs, linear above, the push kill never past 300 s;
  * the tree cache answers exactly as one `git ls-tree` per path; same_claim_order's index answers as the scan did;
  * main's proof admission rules (proof_rules_problem, from lane_check) are read once per main through the tree cache,
    with the answers of one `git ls-tree` per row;
  * the guard's eligibility reads go out together (one round under the main lock), and any incomplete one refuses.
  Round 1:
  * the byte cap: PR traffic never starves [batch] or [site] (a lane whose head waited goes first next turn), a row
    over the cap lands alone, rank is kept within a lane, and a [site] row goes with its prerequisite rows as one
    unit (22 reductions filed before their statements land whole claims, never an empty turn; randomized);
  * both parsers read a wider control (201, 500, ...) as use at 200 (forward compatible), never off;
  * merger_loop.sh restarts in place when writer_publish.py, merger_spacing.sh or group_receipt.py changes, and stops
    the old version's backlog pass;
  * a 2048-deep receipt recovery reads every receipt with one cat-file, inside merger_loop.sh's 90 s bound, and only
    while the writer-receipts switch is live (the base's single 512-deep read otherwise).
On a real PostgreSQL with 028, 035 and 036 (OMA_TEST_HANDOFF_DB=1) and a local bare origin, with SolePublisher.step():
  * a width-200 turn lands 200 PR rows as one 2-parent chain in one push; the default control (no width) lands 60;
  * a force-push of main mid-turn: nothing lands on the rewritten main by lease, the attempt is fenced and released,
    and the 200 rows land on the new main in the next turn, once each;
  * an ambiguous push (the transport times out) that landed is confirmed; one that did not is fenced, released after
    the hold, and published again, once;
  * the per-turn byte cap: rows past it wait undecided and land next turn in their rank order;
  * rollback with 200 rows pending: the control off gives all 200 back (and a staged attempt keeps the barrier up until
    it is resolved), then 036's rollback restores 035's limits;
  * offer_site_bulk offers many [site] sets in one transaction, each all-or-nothing.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

TESTS = Path(__file__).resolve().parent
REPO = TESTS.parent
TOOLS = REPO / 'tools'
sys.path.insert(0, str(TOOLS))
sys.path.insert(0, str(TESTS))
import test_writer_publish as fixture  # noqa: E402
import group_receipt  # noqa: E402
import writer_admission  # noqa: E402
import writer_publish as writer  # noqa: E402

DB = os.environ.get('OMA_TEST_HANDOFF_DB') == '1'
WIDE = 200


def proof(n):
    return f'import Example\n\ntheorem OMA.solution : type_of% @Example.target := by\n  exact?\n-- row {n:04d}\n'


def sql(query):
    return writer_admission.store(query if query.rstrip().endswith(';') else query + ';')


# --- parser agreement ---------------------------------------------------------------------------------------------------
# (line, the reading before C1e: width or None, the reading now). A line that was use keeps its width; 61-200 turn on.
NOW = int(time.time())
FUTURE, PAST = NOW + 86400, 1000000000
CORPUS = [
    (f'use {FUTURE}\n', 60, 60),
    (f'use {FUTURE}', 60, 60),
    (f'use {FUTURE} 1\n', 1, 1),
    (f'use {FUTURE} 40\n', 40, 40),
    (f'use {FUTURE} 60\n', 60, 60),
    (f'use {FUTURE} 61\n', None, 61),
    (f'use {FUTURE} 99\n', None, 99),
    (f'use {FUTURE} 100\n', None, 100),
    (f'use {FUTURE} 200\n', None, 200),
    # Round 1, forward compatible: a well-formed wider width is use, clamped to 200 (never off: a second writer).
    (f'use {FUTURE} 201\n', None, 200),
    (f'use {FUTURE} 999\n', None, 200),
    (f'use {FUTURE} 1000\n', None, 200),
    (f'use {FUTURE} {"9" * 5000}\n', None, 200),
    (f'use {FUTURE} 0\n', None, None),
    (f'use {FUTURE} 060\n', None, None),
    (f'use {FUTURE} 0200\n', None, None),
    (f'use {FUTURE} -5\n', None, None),
    (f'use {FUTURE} 200 x\n', None, None),
    (f'use {FUTURE} 60 x\n', None, None),
    (f'  use\t{FUTURE}\t200  \n', None, 200),
    (f'use {FUTURE} 200\nshadow {FUTURE}\n', None, 200),
    (f'use {FUTURE} 40\nuse {FUTURE} 200\n', 40, 40),
    (f'shadow {FUTURE}\nuse {FUTURE} 200\n', None, None),
    (f'use {PAST} 200\n', None, None),
    (f'use {PAST}\n', None, None),
    (f'shadow {FUTURE} 200\n', None, None),
    (f'off {FUTURE}\n', None, None),
    (f'USE {FUTURE}\n', None, None),
    (f'use {FUTURE}0\n', None, None),
    ('use\n', None, None),
    ('\n', None, None),
    ('', None, None),
    # Bytes bash's `read` keeps in a field (CR, vertical tab, non-ASCII) make the field invalid for every reader.
    (f'use {FUTURE} 200\r\n', None, None),
    # Before C1e Python read "use <expiry>\r" as use (splitlines) and bash as off (the CR stays in the expiry field):
    # a split brain. Every reader now reads it as bash did.
    (f'use {FUTURE}\r\n', 'split', None),
    (f'use {FUTURE} 40\r\n', 'split', None),
    (f'use {FUTURE} 2 00\n', None, None),
    (f'use {FUTURE}\x0b200\n', 'split', None),   # (str.splitlines breaks at a vertical tab; bash does not)
    (f'use {FUTURE} 20٠\n', None, None),
]


def base_reading(raw):
    """The Python reader as it was before C1e (writer_publish.publisher_control at 47e1beec818), for the expected
    'before' column: kept here so the test shows which lines changed meaning."""
    try:
        text = raw.decode()
    except UnicodeDecodeError:
        return None
    fields = (text.splitlines() or [''])[0].split()
    if not 2 <= len(fields) <= 3 or fields[0] != 'use' or not re.fullmatch(r'[1-9][0-9]{9}', fields[1]):
        return None
    width = fields[2] if len(fields) == 3 else '60'
    if not re.fullmatch(r'[1-9][0-9]?', width) or int(width) > 60:
        return None
    return int(width) if time.time() < int(fields[1]) else None


SHELL_READERS = {
    # Each reader's own code, cut from its script, run in a dispatcher root ($root) whose base/ holds the control.
    'merger_spacing': 'cd "$root" && source base/tools/merger_spacing.sh && merger_publisher_use',
    'git_merge': 'cd "$root" && source base/tools/merger_spacing.sh && eval "$(grep -E \'^publisher_owns_main\\(\\)\' '
                 '"$tools/git_merge.sh")" && publisher_owns_main',
    'verdict_one': 'cd "$root" && source base/tools/merger_spacing.sh && '
                   'declare -F merger_publisher_use >/dev/null && merger_publisher_use',
    'merger_loop': 'ROOT=$root; eval "$(sed -n \'/^publisher_requested() {/,/^}/p\' "$tools/merger_loop.sh")" && '
                   'publisher_requested',
    'backlog_pass': 'cd "$root" && out=$(bash <(sed -n \'1,/^fi$/p\' "$tools/backlog_pass.sh" | '
                    'sed -n \'/^# PB3/,/^fi$/p\')) && [[ $out == "backlog pass skipped"* ]]',
}


class ParserAgreement(unittest.TestCase):

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        (self.root / 'base/tools').mkdir(parents=True)
        (self.root / 'base/.github').mkdir()
        shutil.copy(TOOLS / 'merger_spacing.sh', self.root / 'base/tools/merger_spacing.sh')
        (self.root / 'base/tools/merge_by_git').touch()

    def shell(self, reader):
        script = SHELL_READERS[reader]
        result = subprocess.run(['bash', '-c', script], capture_output=True, text=True, timeout=30,
                                env=dict(os.environ, root=str(self.root), tools=str(TOOLS),
                                         GITHUB_WORKSPACE=str(self.root)))
        return result.returncode == 0

    def test_every_reader_reads_every_line_alike_and_old_lines_keep_their_meaning(self):
        control = self.root / 'base/.github/merger-publisher'
        for text, before, now in CORPUS:
            raw = text.encode('utf-8')
            control.write_bytes(raw)
            if before == 'split':
                self.assertIsNotNone(base_reading(raw), repr(text))
                self.assertIsNone(now, repr(text))
            else:
                self.assertEqual(base_reading(raw), before, repr(text))
            if before not in (None, 'split'):
                self.assertEqual(now, before, f'a line valid before C1e changed meaning: {text!r}')
            config = writer.publisher_control(self.root, FUTURE + 10)
            self.assertEqual(config[0] if config else None, now, repr(text))
            for reader in SHELL_READERS:
                self.assertEqual(self.shell(reader), now is not None, f'{reader}: {text!r}')
        control.write_bytes(b'use ' + str(FUTURE).encode() + b' 200\n\xff\xfe\n')  # (non-UTF-8 after the first line)
        self.assertEqual(writer.publisher_control(self.root, FUTURE + 10), (200, FUTURE))
        self.assertTrue(all(self.shell(reader) for reader in SHELL_READERS))
        control.write_bytes(b'use ' + str(FUTURE).encode() + b' 2\x0000\n')  # (bash drops a NUL byte)
        self.assertEqual(writer.publisher_control(self.root, FUTURE + 10), (200, FUTURE))
        self.assertTrue(all(self.shell(reader) for reader in SHELL_READERS))
        control.unlink()
        self.assertIsNone(writer.publisher_control(self.root, FUTURE + 10))
        self.assertFalse(any(self.shell(reader) for reader in SHELL_READERS))

    def test_phase_b_live_reads_each_switch_as_its_reader_does(self):
        # C1e round 3 (Codex P2): merger_loop.sh merger_phaseb_live ignored the width, so "use <future> 060" or
        # "use <future> junk" was live there (the publisher's readers restarted the loop) and off to the publisher. Now
        # each switch is read by its reader's own rules: merger-publisher "use" as merger_publisher_use (= Python's
        # publisher_control), "shadow" as verdict_one.sh publisher_shadow_mode, publisher-lanes as lanes_switch_on.
        github = self.root / 'base/.github'
        live_code = re.search(r'^merger_phaseb_live\(\) \{.*?^\}\n', (TOOLS / 'merger_loop.sh').read_text(), re.M | re.S)
        shadow_code = re.search(r'^publisher_shadow_mode\(\) \{.*?^\}\n', (TOOLS / 'verdict_one.sh').read_text(),
                                re.M | re.S)
        self.assertIsNotNone(live_code)
        self.assertIsNotNone(shadow_code)

        def bash(code, call):
            result = subprocess.run(['bash', '-c', 'set -u\n' + code + call], capture_output=True, text=True,
                                    timeout=30, env=dict(os.environ, ROOT=str(self.root), GITHUB_WORKSPACE=str(self.root)))
            self.assertEqual(result.stderr, '')
            return result.returncode == 0

        def live(publisher=None, lanes=None):
            for name, raw in (('merger-publisher', publisher), ('publisher-lanes', lanes)):
                (github / name).unlink(missing_ok=True)
                if raw is not None:
                    (github / name).write_bytes(raw)
            return bash(live_code[0], 'merger_phaseb_live')

        lines = [text for text, _, _ in CORPUS] + [
            f'shadow {FUTURE}\n', f'shadow {FUTURE}', f'shadow {FUTURE} 200\n', f'shadow {PAST}\n', f'shadow {FUTURE}\r\n',
            f'shadow 0{FUTURE}\n', f'use {FUTURE} junk\n', f'use {FUTURE} 060\n', f'use {FUTURE} 60 extra\n',
            f'use {FUTURE} 0\n', f'use junk\n', f'off {FUTURE}\n', f'use {PAST} 200\n', '']
        for text in lines:
            raw = text.encode('utf-8')
            # (the shell readers see the control in base/ of the dispatcher's root: write it there for them)
            (github / 'merger-publisher').write_bytes(raw)
            expected = self.shell('merger_spacing') or bash(shadow_code[0], 'publisher_shadow_mode')
            self.assertEqual(live(publisher=raw), expected, repr(text))
        for text in (f'use {FUTURE} 060\n', f'use {FUTURE} junk\n', f'use {FUTURE} 0\n', f'use {FUTURE} 200 x\n',
                     f'shadow {FUTURE} 200\n'):
            self.assertFalse(live(publisher=text.encode()), f'malformed switch line read as live: {text!r}')
        self.assertTrue(live(publisher=f'use {FUTURE} 060\n'.encode(), lanes=f'use {FUTURE}\n'.encode()))
        for text in (f'use {FUTURE}\n', f'use {FUTURE}', f'use {FUTURE} anything after\n', f'  use\t{FUTURE}\n',
                     f'use {FUTURE}\r\n', f'use {FUTURE}\x0bjunk\n', f'use {PAST}\n', f'use {NOW - 5}\n', 'use junk\n',
                     f'use 0{FUTURE}\n', 'use 99999999999\n', 'use 9999999999999\n', f'use -{FUTURE}\n', f'use +{FUTURE}\n',
                     f'shadow {FUTURE}\n', f'USE {FUTURE}\n', 'use\n', '\n', '', f'off\nuse {FUTURE}\n'):
            (github / 'merger-publisher').unlink(missing_ok=True)
            got = live(lanes=text.encode())
            self.assertEqual(got, writer.lanes_switch_on(self.root), repr(text))
        self.assertFalse(live(lanes=b'use junk\n'))
        self.assertTrue(live(lanes=f'use {FUTURE} anything\n'.encode()))
        # Round 4: the bytes the publisher reads differently from a shell `read` (CRLF and a lone CR, NUL, Unicode line
        # ends and spaces, invalid UTF-8): merger_phaseb_live agrees with lanes_switch_on on each.
        F = str(FUTURE).encode()
        for raw in (b'use ' + F + b'\r\n', b'use ' + F + b'\r', b'use\r' + F + b'\n', b'use ' + F + b'\x00\n',
                    b'use\x00 ' + F + b'\n', b'\x00use ' + F + b'\n', b'use ' + F + b' \x00junk\n',
                    'use\u00a0'.encode() + F + b'\n', 'use\u3000'.encode() + F + b'\n', 'use\u2003'.encode() + F + b'\n',
                    b'use\x1f' + F + b'\n', 'use '.encode() + F + '\u2028junk'.encode(), b'use ' + F + b'\x85',
                    'use \u0661\u0662'.encode() + b'\n', b'use ' + F + b' \xff\n', b'\xffuse ' + F + b'\n',
                    b'use ' + F + b'\xc3\n', '\ufeffuse '.encode() + F + b'\n', b'\r\nuse ' + F + b'\n',
                    b'use ' + F + b'\x1c', b'off\x0buse ' + F + b'\n'):
            (github / 'merger-publisher').unlink(missing_ok=True)
            got = live(lanes=raw)
            self.assertEqual(got, writer.lanes_switch_on(self.root), repr(raw))
        self.assertFalse(live(lanes=b'use ' + F + b' \xff\n'))     # invalid UTF-8: off to the publisher, off here
        self.assertTrue(live(lanes='use\u00a0'.encode() + F + b'\n'))   # a Unicode space separates fields for it
        self.assertFalse(live(lanes=b'use\x00 ' + F + b'\n'))       # a NUL stays in the field (bash's read drops it)
        # Round 4: "use" is live only with tools/merge_by_git on main, as merger_publisher_use and publisher_control
        # require; "shadow" does not need it (publisher_shadow_mode).
        marker = self.root / 'base/tools/merge_by_git'
        self.assertTrue(marker.is_file())
        try:
            marker.unlink()
            for text in [t for t, _, _ in CORPUS] + [f'shadow {FUTURE}\n', f'shadow {PAST}\n']:
                raw = text.encode('utf-8')
                (github / 'merger-publisher').write_bytes(raw)
                expected = (self.shell('merger_spacing') or bash(shadow_code[0], 'publisher_shadow_mode'))
                self.assertEqual(live(publisher=raw), expected, repr(text))
                self.assertIsNone(writer.publisher_control(self.root, NOW + 10 ** 6), repr(text))
            self.assertFalse(live(publisher=f'use {FUTURE} 200\n'.encode()))
            self.assertTrue(live(publisher=f'shadow {FUTURE}\n'.encode()))
        finally:
            marker.write_text('')

    def test_no_reader_parses_the_use_line_by_itself(self):
        # Every shell reader of the control's "use" line goes through merger_publisher_use; the only other line parser
        # is verdict_one.sh's "shadow" reading (which takes no width), and Python's is publisher_control.
        for path in sorted(TOOLS.glob('*.sh')):
            for number, line in enumerate(path.read_text(errors='replace').splitlines(), 1):
                if 'merger-publisher' in line and '<' in line and 'read' in line:
                    self.assertIn(path.name, ('merger_spacing.sh', 'verdict_one.sh'), f'{path.name}:{number}')
        verdict = (TOOLS / 'verdict_one.sh').read_text()
        self.assertIn('[[ $mode == shadow && $expiry =~ ^[1-9][0-9]{9}$ && -z $extra ]]', verdict)
        python = [p.name for p in TOOLS.glob('*.py') if 'merger-publisher' in p.read_text(errors='replace')
                  or 'PUBLISHER_CONTROL' in p.read_text(errors='replace')]
        # batch_handover.py only asks whether the file is there: with any publisher control it hands nothing over.
        self.assertEqual(sorted(python), ['batch_handover.py', 'writer_publish.py'])
        named = [line for line in (TOOLS / 'batch_handover.py').read_text().splitlines() if 'merger-publisher' in line]
        self.assertEqual(len(named), 1)
        self.assertIn('(self.base / ".github/merger-publisher").exists()', named[0])


# --- no database: receipts, depths, timeouts, caches ---------------------------------------------------------------------
class Mechanics(unittest.TestCase):

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def git(self, repo, *args, **kwargs):
        return writer.git(repo, *args, **kwargs)

    def test_timeouts_are_the_base_ones_up_to_60_and_scale_above(self):
        for count in (0, 1, 32, 60):
            self.assertEqual(writer.scaled(45, count), 45)
            self.assertEqual(writer.scaled(35, count), 35)
            self.assertEqual(writer.turn_kill(150, count), 150)
        self.assertEqual(writer.scaled(45, 200), 150)
        self.assertEqual(writer.scaled(35, 120), 70)
        self.assertEqual(writer.turn_kill(150, 90), 225)
        self.assertEqual(writer.turn_kill(150, 200), 300)  # (never past 035's release hold of 310 s minus the margin)
        self.assertEqual(writer.turn_kill(300, 200), 300)
        self.assertEqual(writer.member_cap(60), 500)
        self.assertEqual(writer.member_cap(61), writer.FRONTIER_LIMIT)
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='0', OMA_PUBLISHER_GUARD_READS='1'):
            self.assertEqual((writer.turn_bytes(), writer.guard_reads()), (0, 1))
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='x'):
            self.assertEqual(writer.turn_bytes(), writer.TURN_BYTES)

    def test_fetch_fallback_and_timeout_follow_the_ref_count(self):
        calls = []

        def fetch(repo, refs, **options):
            calls.append((list(refs), options.get('timeout')))
            if len(refs) > 1:
                raise subprocess.CalledProcessError(1, 'git', stderr='fatal: something else\n')

        with patch.object(writer, 'fetch_refs', fetch):
            for count, singles, wide in ((10, 4, True), (60, 4, True), (120, 8, True), (200, 14, True),
                                         (200, 4, False), (120, 4, False)):
                calls.clear()
                refs = {f'refs/pull/{n}/head' for n in range(1, count + 1)}
                writer.fetch_inputs(self.root, [], refs, wide)
                self.assertEqual(len([c for c in calls if len(c[0]) == 1]), singles, (count, wide))
                self.assertEqual(calls[0][1], writer.scaled(35, count) if wide else None)  # (None: fetch_refs' 35)

    def chain_repo(self, members):
        repo = self.root / f'r{members}'
        self.git(self.root, 'init', '-q', '-b', 'main', repo)
        tree = self.git(repo, 'mktree', data='')
        main = self.git(repo, *group_receipt.IDENTITY, 'commit-tree', tree, '-m', 'main')
        spool, results = self.root / f'spool{members}', self.root / f'results{members}'
        spool.mkdir()
        lines, parent = [], main
        for n in range(1, members + 1):
            head = self.git(repo, *group_receipt.IDENTITY, 'commit-tree', tree, '-m', f'head {n}')
            merge = self.git(repo, *group_receipt.IDENTITY, 'commit-tree', tree, '-p', parent, '-p', head, '-m', f'm{n}')
            (spool / f'1.{n}.1').write_text(f'{n}\t{head}\tproofs/p{n}.lean\tnew\t1\tx\t-\n')
            lines.append(f'1.{n}.1\tOK\t{merge}')
            parent = merge
        results.write_text('\n'.join(lines) + '\n')
        return repo, spool, results, main, parent

    def test_a_200_member_chain_is_journaled_in_32_member_segments_old_readers_accept(self):
        repo, spool, results, main, tip = self.chain_repo(200)
        receipt = group_receipt.prepare_chain(str(repo), spool, results, main, tip, None)
        chain = self.git(repo, 'log', '--first-parent', '--format=%H', receipt).splitlines()
        self.assertEqual(len(chain), 7)  # 6 x 32 + 8
        sizes = []
        for commit in reversed(chain):
            records = group_receipt.read_receipt(str(repo), commit)  # (read_receipt accepts at most 60 members)
            sizes.append(len(records))
        self.assertEqual(sizes, [32] * 6 + [8])
        self.assertEqual(json.loads(self.git(repo, 'show', f'{chain[0]}:group.json'))['tip'], tip)
        repo, spool, results, main, tip = self.chain_repo(201)
        with self.assertRaisesRegex(ValueError, 'incomplete'):
            group_receipt.prepare_chain(str(repo), spool, results, main, tip, None)

    def journal(self, commits):
        """A bare origin whose receipt ref has `commits` empty receipts (version 2: no credit), and a clone."""
        origin = self.root / 'origin.git'
        self.git(self.root, 'init', '-q', '--bare', origin)
        body = json.dumps(dict(version=2, base='1' * 40, tip='2' * 40, lanes=[]))
        # (one fast-import stream: thousands of commit-tree calls would take minutes)
        stream = [f'blob\nmark :1000000\ndata {len(body)}\n{body}']
        for n in range(1, commits + 1):
            message = f'r{n}'
            stream.append(f'commit {group_receipt.REF}\nmark :{n}\ncommitter t <t@t> {1700000000 + n} +0000\n'
                          f'data {len(message)}\n{message}\nM 100644 :1000000 group.json\n')
        subprocess.run(['git', '-C', str(origin), 'fast-import', '--quiet'], input='\n'.join(stream) + '\n',
                       text=True, check=True, timeout=120)
        clone = self.root / 'clone'
        self.git(self.root, 'init', '-q', clone)
        self.git(clone, 'remote', 'add', 'origin', origin.as_uri())
        return origin, clone

    def test_recovery_reads_512_first_and_deeper_only_past_a_full_window(self):
        origin, clone = self.journal(700)
        chain = self.git(origin, 'log', '--first-parent', '--format=%H', group_receipt.REF).splitlines()
        inbox, cursor = self.root / 'inbox', self.root / 'cursor'
        depths = []
        real = group_receipt.receipt_chain

        def spy(repo, tip, depth, timeout, deadline=None):
            depths.append(depth)
            return real(repo, tip, depth, timeout, deadline)

        with patch.object(group_receipt, 'receipt_chain', spy):
            for deep in (False, True):
                cursor.write_text(chain[100] + '\n')     # inside 512: one read, as before
                self.assertEqual(group_receipt.recover(str(clone), inbox, cursor, deep=deep), 0)
                self.assertEqual(depths, [512])
                depths.clear()
            # Round 1: without `deep` (the writer-receipts switch off: merger_loop.sh passes it only while it is live)
            # exactly the base: one 512-deep read, and past it the base's error, the cursor kept.
            cursor.write_text(chain[600] + '\n')
            with self.assertRaises(ValueError):
                group_receipt.recover(str(clone), inbox, cursor)
            self.assertEqual((depths, cursor.read_text().strip()), ([512], chain[600]))
            depths.clear()
            cursor.write_text(chain[600] + '\n')     # past 512, deep: the base raised; now read 2048 deep
            self.assertEqual(group_receipt.recover(str(clone), inbox, cursor, deep=True), 0)
            self.assertEqual(depths, [512, 2048])
            self.assertEqual(cursor.read_text().strip(), chain[0])
            depths.clear()
            cursor.unlink()                           # no cursor, 700 receipts: within the deeper window
            group_receipt.recover(str(clone), inbox, cursor, deep=True)
            self.assertEqual(depths, [512, 2048])
            depths.clear()
            cursor.unlink()
            with self.assertRaisesRegex(ValueError, 'exceeds the recovery window'):
                group_receipt.recover(str(clone), inbox, cursor)   # (not deep: the base's error)
            self.assertEqual(depths, [512])

    def test_landed_looks_512_deep_then_deeper(self):
        origin, clone = self.journal(700)
        chain = self.git(origin, 'log', '--first-parent', '--format=%H', group_receipt.REF).splitlines()
        # (landed() reads main and the journal alike; here both refs name the same long history)
        refs = {writer.MAIN: chain[0], writer.JOURNAL: chain[0]}
        self.git(origin, 'update-ref', writer.MAIN, chain[0])
        fetched = []
        real = writer.fetch_refs

        def spy(repo, refs_, **options):
            fetched.append(options['depth'])
            return real(repo, refs_, **options)

        with patch.object(writer, 'fetch_refs', spy):
            plan = dict(main_after=chain[300], journal_after=chain[300], journal_before='0' * 40)
            self.assertTrue(writer.landed(clone, plan, refs))
            self.assertEqual(fetched, [512, 512])
            fetched.clear()
            plan = dict(main_after=chain[650], journal_after=chain[650], journal_before='0' * 40)
            self.assertFalse(writer.landed(clone, plan, refs))  # (the dedicated writer: 512 as before)
            self.assertEqual(fetched, [512])
            fetched.clear()
            self.assertTrue(writer.landed(clone, plan, refs, deep=True))  # (the sole publisher)
            self.assertEqual(fetched, [512, 2048, 512, 2048])
            fetched.clear()
            plan = dict(main_after='3' * 40, journal_after=chain[5], journal_before='0' * 40)
            self.assertFalse(writer.landed(clone, plan, refs, deep=True))  # (not within 700: the whole history read)
            self.assertEqual(fetched, [512, 2048])

    def test_the_tree_cache_answers_as_git_ls_tree_does(self):
        repo = self.root / 'r'
        self.git(self.root, 'init', '-q', '-b', 'main', repo)
        for name in ('statements/a.lean', 'statements/b.lean', "reductions/c.R1.lean", "proofs/x'y.lean",
                     'proofs/d.lean'):
            (repo / name).parent.mkdir(exist_ok=True)
            (repo / name).write_text(name)
        self.git(repo, 'add', '.')
        self.git(repo, '-c', 'user.name=t', '-c', 'user.email=t@t', 'commit', '-qm', 'x')
        commit = self.git(repo, 'rev-parse', 'HEAD')
        trees = writer.TreeCache(repo)
        paths = ['statements/a.lean', 'statements/zz.lean', 'reductions/c.R1.lean', "proofs/x'y.lean", 'proofs',
                 'proofs/d.lean', 'statements/b.lean', 'nothing/here.lean']
        trees.load(commit, paths)
        self.assertEqual(trees.calls, 2)  # (one for every <dir>/<file>.lean path; 'proofs' alone, as a directory)
        for path in paths:
            self.assertEqual(trees.entry(commit, path), self.git(repo, 'ls-tree', commit, '--', path), path)
        self.assertEqual(trees.calls, 2)
        trees.entry(commit, 'statements/new.lean')
        self.assertEqual(trees.calls, 3)
        trees.retain(commit)
        self.assertEqual(trees.entry(commit, 'statements/a.lean'), self.git(repo, 'ls-tree', commit, '--',
                                                                            'statements/a.lean'))
        trees.retain('f' * 40)
        self.assertEqual(trees.entries, {})
        self.assertEqual(writer.prerequisite_chain('proofs/x.R1.H2.lean'), ['reductions/x.R1.lean', 'statements/x.lean'])

    def test_proof_rules_are_read_once_per_main_for_a_whole_turn(self):
        # proof_rules_problem asks main's tools/lint.py and tools/large_proofs.txt for every [site] row with a proof; the
        # answer is the same for the whole turn, so with the turn's TreeCache main's two entries are read once (two git
        # calls for 302 rows, not 500), and every row gets the answer one ls-tree per row gives.
        repo = self.root / 'r'
        self.git(self.root, 'init', '-q', '-b', 'main', repo)
        (repo / 'tools').mkdir()
        (repo / 'tools/lint.py').write_text('print(1)\n')
        self.git(repo, 'add', '.')
        self.git(repo, '-c', 'user.name=t', '-c', 'user.email=t@t', 'commit', '-qm', 'x')
        main = self.git(repo, 'rev-parse', 'HEAD')
        lint = self.git(repo, 'rev-parse', 'HEAD:tools/lint.py')
        now = {'tools/lint.py': lint, 'tools/large_proofs.txt': ''}
        before = {'tools/lint.py': '1' * 40, 'tools/large_proofs.txt': ''}
        rows = [dict(id=n, lane='site', files=[dict(path=f'proofs/p{n}.lean', blob='2' * 40)],
                     landing=dict(rules=now if n % 3 else before, checker='stock')) for n in range(300)]
        rows += [dict(id=300, lane='site', files=[dict(path='statements/s.lean', blob='2' * 40)],
                      landing=dict(rules=before, checker='stock')),     # (no proof: not checked)
                 dict(id=301, lane='site', files=[dict(path='proofs/q.lean', blob='2' * 40)],
                      landing=dict(checker='stock'))]  # (no rules)
        calls = []
        real = subprocess.run  # (writer.git: subprocess.run since 100640b, stderr captured)

        def spy(args, *a, **k):
            if 'ls-tree' in args:
                calls.append(args)
            return real(args, *a, **k)

        with patch.object(writer.subprocess, 'run', spy):
            plain = [writer.proof_rules_problem(repo, main, row) for row in rows]
            self.assertEqual(len(calls), 100 + 2 * 200)  # (no cache: a changed lint.py ends the row's reads)
            calls.clear()
            trees = writer.TreeCache(repo)
            trees.retain(main)
            cached = [writer.proof_rules_problem(repo, main, row, trees) for row in rows]
            self.assertEqual(len(calls), 2)
        self.assertEqual(cached, plain)
        self.assertEqual(cached.count(None), 200 + 2)
        self.assertEqual(cached[0], 'proof-rules-changed proofs/p0.lean')
        # and lane_check hands the publisher's TreeCache to it
        publisher = writer.SolePublisher.__new__(writer.SolePublisher)
        publisher.repo, publisher.trees = repo, trees
        seen = []
        with patch.object(writer, 'proof_rules_problem', lambda *args: seen.append(args) or 'stop'):
            self.assertEqual(publisher.lane_check(main, rows[0], {}, set()), 'stop')
        self.assertIs(seen[0][3], trees)

    def test_same_claim_order_by_index_answers_as_the_scan(self):
        # The round-11 rule, by a direct scan of every undecided row (the code before C1d), against the indexed one.
        import random
        rng = random.Random(7)
        site, lines = [], []
        for claim in range(12):
            names = [f'n{claim}_{k}' for k in range(10)]
            unit = {}
            for name in names:
                unit[f'statements/{name}.lean'] = f'{rng.randrange(16**40):040x}'
                unit[f'proofs/{name}.lean'] = f'{rng.randrange(16**40):040x}'
            for path, blob in unit.items():
                row_id = len(lines) + 1
                filed = 1000 + rng.randrange(6)
                lines.append(f'{row_id}|c{claim}|{path}|{blob}|{filed}|{row_id}')
                if rng.random() < 0.8:
                    site.append(dict(id=row_id, lane='site', files=[dict(path=path, blob=blob)],
                                     landing=dict(claim=f'c{claim}', unit=unit)))
        rng.shuffle(site)

        def old(publisher, rows, limit):
            undecided = {}
            for line in lines:
                item, claim, path, blob, filed, seq = line.split('|')
                undecided[int(item)] = (claim, path, blob, (float(filed), int(seq), int(item)))
            rows = sorted((r for r in rows if r['id'] in undecided), key=lambda r: undecided[r['id']][3])[:limit]
            landing = {r['id'] for r in rows}
            while True:
                late = []
                for row in rows:
                    claim, path, _, rank = undecided[row['id']]
                    unit, seen = writer.unit_files(row), set()
                    while (pre := writer.prerequisite_of(path)) and pre not in seen and pre in unit:
                        seen.add(pre)
                        if any(o not in landing and (c, p, b) == (claim, pre, unit[pre]) and r < rank
                               for o, (c, p, b, r) in undecided.items()):
                            late.append(row)
                            break
                        path = pre
                if not late:
                    return rows
                landing -= {r['id'] for r in late}
                rows = [r for r in rows if r not in late]

        publisher = writer.SolePublisher.__new__(writer.SolePublisher)
        publisher.log = lambda message: None
        with patch.object(writer, 'store', lambda query: '\n'.join(lines)):
            for limit in (5, 50, 1000):
                new = writer.SolePublisher.same_claim_order(publisher, list(site), limit)
                self.assertEqual([r['id'] for r in new], [r['id'] for r in old(publisher, list(site), limit)], limit)

    def test_the_byte_cap_keeps_a_prefix_in_landing_order_and_holds_dependents_of_waiting_rows(self):
        repo = self.root / 'r'
        self.git(self.root, 'init', '-q', '-b', 'main', repo)
        blob = lambda text: self.git(repo, 'hash-object', '-w', '--stdin', data=text)  # noqa: E731
        sizes = {}

        def row(lane, n, text, **fields):
            oid = blob(text)
            sizes[oid] = len(text)
            if lane == 'pr':
                return dict(id=n, pr=n, blob=oid, path=f'proofs/p{n}.lean', **fields)
            return dict(id=n, lane=lane, files=[dict(path=fields.pop('path', f'proofs/l{n}.lean'), blob=oid)],
                        **fields)

        statement = row('site', 30, 's' * 100, path='statements/x.lean', landing=dict(claim='c1'))
        unit = {'statements/x.lean': statement['files'][0]['blob']}
        proof = row('site', 31, 'p' * 10, path='proofs/x.lean', landing=dict(claim='c1', unit=unit))
        statement['landing']['unit'] = dict(unit, **{'proofs/x.lean': proof['files'][0]['blob']})
        other = row('site', 32, 'o' * 10, path='proofs/y.lean', landing=dict(claim='c2', unit={}))
        prs = [row('pr', n, chr(64 + n) * 100) for n in (1, 2)]
        batch = [row('batch', 20, 'b' * 100)]
        publisher = writer.SolePublisher.__new__(writer.SolePublisher)
        publisher.repo, publisher.byte_waits, publisher.log = repo, 0, lambda message: None
        cap = lambda rows, batch_, site: writer.SolePublisher.cap_bytes(publisher, rows, batch_, site)  # noqa: E731
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='0'):
            self.assertEqual(cap(prs, batch, [statement, proof, other]), (prs, batch, [statement, proof, other], False))
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='150'):
            self.assertEqual(cap(prs, batch, [statement]), (prs[:1], [], [], True))  # (a prefix; the rest wait)
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='50'):
            self.assertEqual(cap(prs, [], []), (prs[:1], [], [], True))  # (the first member always goes)
        # Round 1: the proof (filed first) goes with its claim's statement, which it was checked against, as one unit
        # (110 bytes): it does not fit after the PR rows and the batch, so the [site] lane waits whole, in its rank
        # (the other claim's row after it waits too) ...
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='320'):
            rows, batch_, site, capped = cap(prs, batch, [proof, other, statement])
        self.assertEqual((rows, batch_, [r['id'] for r in site], capped), (prs, batch, [], True))
        self.assertEqual(publisher.byte_waits, 3 + 1 + 3)
        # ... and goes first in the next turn: proof and statement together, then the other claim; the PR rows fill
        # the rest, and the batch row, which no longer fits, goes first in the turn after.
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='320'):
            rows, batch_, site, capped = cap(prs, batch, [proof, other, statement])
        self.assertEqual((rows, batch_, [r['id'] for r in site], capped), (prs, [], [31, 32, 30], True))
        self.assertEqual(publisher.cap_waits, dict(pr=0, batch=1, site=0))

    # --- round 1 ---------------------------------------------------------------------------------------------------
    def cap_fixture(self):
        """(publisher, cap, pr, batch, site) for SolePublisher.cap_bytes on a scratch repository's blobs."""
        repo = self.root / 'cap'
        self.git(self.root, 'init', '-q', '-b', 'main', repo)
        publisher = writer.SolePublisher.__new__(writer.SolePublisher)
        publisher.repo, publisher.byte_waits, publisher.log = repo, 0, lambda message: None
        made = []

        def blob(size):
            made.append(None)
            text = f'{len(made)}:'.ljust(size, 'x')
            self.assertEqual(len(text), size)
            return self.git(repo, 'hash-object', '-w', '--stdin', data=text)

        def pr(n, size):
            return dict(id=n, pr=n, blob=blob(size), path=f'proofs/p{n}.lean')

        def batch(n, size):
            return dict(id=n, lane='batch', files=[dict(path=f'proofs/b{n}.lean', blob=blob(size))])

        def site(n, path, size, claim, unit=None):
            return dict(id=n, lane='site', files=[dict(path=path, blob=blob(size))],
                        landing=dict(claim=claim, unit=dict(unit or {})))

        def cap(rows, batch_, site_):
            return writer.SolePublisher.cap_bytes(publisher, rows, batch_, site_)
        return publisher, cap, pr, batch, site

    def test_heavy_pr_traffic_never_starves_batch_or_site_under_the_byte_cap(self):
        # Blocker 1: PR rows alone fill the cap every turn. At f228d32 the cap took PR rows first and stopped at the
        # first row that did not fit: the [batch] and [site] rows never landed (the batch reservation overridden).
        publisher, cap, pr, batch, site = self.cap_fixture()
        prs = [pr(n, 100) for n in range(1, 6)]
        lane_batch, lane_site = batch(20, 50), site(30, 'proofs/s.lean', 50, 'c1')
        landed = {}
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='300'):
            for turn in range(1, 4):
                rows, batch_, site_, capped = cap(prs, [lane_batch], [lane_site])
                self.assertTrue(capped)
                self.assertEqual(rows, prs[:len(rows)])  # (PR rows keep their rank: a prefix)
                landed.setdefault('pr', turn) if rows else None
                landed.setdefault('batch', turn) if batch_ else None
                landed.setdefault('site', turn) if site_ else None
        self.assertEqual(landed, dict(pr=1, batch=2, site=2))
        # A single row larger than the cap waits one turn behind PR traffic, then lands alone, first.
        publisher, cap, pr, batch, site = self.cap_fixture()
        prs, huge = [pr(n, 100) for n in range(1, 6)], batch(20, 1000)
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='300'):
            self.assertEqual(cap(prs, [huge], []), (prs[:3], [], [], True))
            self.assertEqual(cap(prs, [huge], []), ([], [huge], [], True))
            self.assertEqual(cap(prs, [huge], []), (prs[:3], [], [], True))  # (the PR rows' turn again)
        # Rank within a lane is kept: a [batch] row that does not fit is never passed by a later smaller one.
        publisher, cap, pr, batch, site = self.cap_fixture()
        first, small = batch(21, 250), batch(22, 10)
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='300'):
            rows, batch_, _, _ = cap([pr(2, 100)], [first, small], [])
            self.assertEqual(batch_, [])  # (the 250-byte row does not fit after the PR row; the 10-byte one waits too)

    def test_a_capped_turn_lands_whole_prerequisite_chains_and_never_empties(self):
        # Blocker 2: 22 claims, each a reduction (190 bytes) filed before its statement (10 bytes). At f228d32 the cap
        # kept 21 reductions, then dropped every one of them because its statement waited: 0 rows, every turn.
        publisher, cap, pr, batch, site = self.cap_fixture()
        reductions, statements = [], []
        for n in range(22):
            statement = site(100 + n, f'statements/c{n}.lean', 10, f'claim{n}')
            unit = {f'statements/c{n}.lean': statement['files'][0]['blob']}
            reduction = site(n, f'reductions/c{n}.R1.lean', 190, f'claim{n}', unit)
            statement['landing']['unit'] = dict(unit, **{f'reductions/c{n}.R1.lean': reduction['files'][0]['blob']})
            reductions.append(reduction)
            statements.append(statement)
        turn = reductions + statements    # (rank order: every reduction was filed before its statement)
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES=str(21 * 190)):
            rows, batch_, kept, capped = cap([], [], turn)
        self.assertTrue(capped)
        ids = {row['id'] for row in kept}
        self.assertEqual(ids, set(range(19)) | set(range(100, 119)))   # 19 whole claims (200 bytes each) fit in 3990
        self.assertEqual(kept, [row for row in turn if row['id'] in ids])   # (in the turn's order)
        self.assertEqual(publisher.byte_waits, 44 - 38)
        # One chain larger than the cap lands alone, whole.
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='50'):
            rows, batch_, kept, capped = cap([], [], turn)
        self.assertEqual([row['id'] for row in kept], [0, 100])
        # Two levels: a proof needs its reduction, which needs its statement; all three are one unit, whatever rank.
        publisher, cap, pr, batch, site = self.cap_fixture()
        statement = site(1, 'statements/d.lean', 10, 'd')
        reduction = site(2, 'reductions/d.R1.lean', 10, 'd', {'statements/d.lean': statement['files'][0]['blob']})
        proof_row = site(3, 'proofs/d.R1.H1.lean', 10, 'd', {'reductions/d.R1.lean': reduction['files'][0]['blob'],
                                                             'statements/d.lean': statement['files'][0]['blob']})
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='1'):
            self.assertEqual([r['id'] for r in cap([], [], [proof_row, reduction, statement])[2]], [3, 2, 1])

    def test_the_byte_cap_always_lands_a_unit_and_never_a_row_without_its_prerequisites(self):
        # Randomized: any mix of lanes, sizes, caps and same-claim prerequisite chains (filed in any order).
        import random
        rng = random.Random(1215)
        publisher, cap, pr, batch, site = self.cap_fixture()
        pool = [rng.choice((10, 50, 200, 800)) for _ in range(12)]
        for trial in range(60):
            prs = [pr(trial * 1000 + n, rng.choice(pool)) for n in range(rng.randrange(0, 5))]
            batches = [batch(trial * 1000 + 100 + n, rng.choice(pool)) for n in range(rng.randrange(0, 3))]
            sites = []
            for c in range(rng.randrange(0, 6)):
                claim = f't{trial}c{c}'
                statement = site(trial * 1000 + 200 + c, f'statements/{claim}.lean', rng.choice(pool), claim)
                group = [statement]
                if rng.random() < 0.7:
                    group.append(site(trial * 1000 + 300 + c, f'proofs/{claim}.lean', rng.choice(pool), claim,
                                      {f'statements/{claim}.lean': statement['files'][0]['blob']}))
                rng.shuffle(group)
                sites.extend(group)
            rng.shuffle(sites)
            if not prs and not batches and not sites:
                continue
            with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES=str(rng.choice((10, 100, 500, 1200)))):
                rows, batch_, kept, _ = cap(prs, batches, sites)
            self.assertTrue(rows or batch_ or kept, trial)
            kept_ids = {row['id'] for row in kept}
            for row in kept:
                for pre, blob_ in writer.unit_files(row).items():
                    suppliers = [o for o in sites if o['files'][0]['path'] == pre and o['files'][0]['blob'] == blob_]
                    self.assertTrue(all(o['id'] in kept_ids for o in suppliers), trial)
            self.assertEqual(rows, prs[:len(rows)])
            self.assertEqual(batch_, batches[:len(batch_)])

    def test_both_parsers_read_a_wider_control_as_use_clamped(self):
        # Forward compatibility (blocker 3): a later widening (500) read by this version is use at MAX_WIDTH, never
        # off (the ordinary writers' path: a second writer to main). At f228d32 both readers said off.
        root = self.root / 'dispatch'
        (root / 'base/tools').mkdir(parents=True)
        (root / 'base/.github').mkdir()
        shutil.copy(TOOLS / 'merger_spacing.sh', root / 'base/tools/merger_spacing.sh')
        (root / 'base/tools/merge_by_git').touch()
        for width in ('201', '500', '1000', '9' * 40):
            (root / 'base/.github/merger-publisher').write_text(f'use {FUTURE} {width}\n')
            self.assertEqual(writer.publisher_control(root, FUTURE + 10), (writer.MAX_WIDTH, FUTURE), width)
            shell = subprocess.run(['bash', '-c', 'cd "$GITHUB_WORKSPACE" && source base/tools/merger_spacing.sh && '
                                    'merger_publisher_use'], env=dict(os.environ, GITHUB_WORKSPACE=str(root)),
                                   timeout=30)
            self.assertEqual(shell.returncode, 0, width)
        for junk in ('0500', '0', '500x', '5 00'):
            (root / 'base/.github/merger-publisher').write_text(f'use {FUTURE} {junk}\n')
            self.assertIsNone(writer.publisher_control(root, FUTURE + 10), junk)

    def test_the_merger_restarts_in_place_on_a_new_publisher_reader(self):
        # Blocker 3 (round 1): the in-place restart (merger_loop.sh) followed merger_loop.sh alone; a running publisher,
        # the slots and the backlog pass kept an older reader of the control. Round 2 (Codex P2): the three readers
        # are watched only while Phase B is live (the publisher control shadow or use, or the lanes' switch use); with
        # it off the rule is exactly the base's (merger_loop.sh alone). Run on the loop's own functions.
        script = (TOOLS / 'merger_loop.sh').read_text()
        block = re.search(r'^MERGER_READER_FILES=.*?^SELF_SHA=.*?\n', script, re.M | re.S)
        self.assertIsNotNone(block)
        self.assertIn('if merger_version_changed ||', script)
        root = self.root / 'loop'
        tools, github = root / 'base/tools', root / 'base/.github'
        readers = ('writer_publish.py', 'merger_spacing.sh', 'group_receipt.py')

        def restarts(publisher=None, lanes=None, change='', by_git=True):
            """Does a loop started with the files at v1 and the controls given restart after `change` (shell)?"""
            shutil.rmtree(root, ignore_errors=True)
            tools.mkdir(parents=True)
            github.mkdir(parents=True)
            if by_git:
                (tools / 'merge_by_git').touch()
            for name in ('merger_loop.sh', 'writer_admission.py') + readers:
                (tools / name).write_text(f'{name} v1\n')
            for name, line in (('merger-publisher', publisher), ('publisher-lanes', lanes)):
                if line is not None:
                    (github / name).write_text(line + '\n')
            result = subprocess.run(
                ['bash', '-c', 'set -u; SELF="$ROOT/base/tools/merger_loop.sh"; cd "$ROOT/base"\n'
                 + block[0] + change + '\nmerger_version_changed'],
                capture_output=True, text=True, env=dict(os.environ, ROOT=str(root)), timeout=30)
            self.assertEqual(result.stderr, '')
            return result.returncode == 0

        def edit(name):
            return f'echo v2 > tools/{name}'

        live, past = f'use {NOW + 3600}', f'use {NOW - 3600}'
        # Nothing changed: no restart, whatever the controls.
        for publisher in (None, live, f'shadow {NOW + 3600}'):
            self.assertFalse(restarts(publisher))
        # The loop's own script: always (the base's rule), with Phase B off or on.
        for publisher in (None, 'off', past, live):
            self.assertTrue(restarts(publisher, change=edit('merger_loop.sh')), publisher)
        # Phase B off (absent, off, expired, malformed, lanes' switch shadow or expired): the readers do not restart it.
        for publisher, lanes in ((None, None), ('off', None), (past, None), (f'shadow {NOW - 10}', None),
                                 ('use junk', None), ('used 9999999999', None), (None, f'shadow {NOW + 3600}'),
                                 (f'{live} 060', None), (f'{live} junk', None), (f'{live} 200 x', None),
                                 (f'shadow {NOW + 3600} 200', None), (None, 'use junk'),
                                 (None, f'use {NOW - 10}'), (None, 'off')):
            for name in readers:
                self.assertFalse(restarts(publisher, lanes, change=edit(name)), (publisher, lanes, name))
            self.assertFalse(restarts(publisher, lanes, change='rm tools/group_receipt.py'), (publisher, lanes))
        # Phase B live (publisher use, with or without a width, or shadow; or the lanes' switch use): each reader does.
        for publisher, lanes in ((live, None), (f'{live} 200', None), (f'shadow {NOW + 3600}', None),
                                 (None, f'use {NOW + 3600}')):
            for name in readers:
                self.assertTrue(restarts(publisher, lanes, change=edit(name)), (publisher, lanes, name))
            self.assertTrue(restarts(publisher, lanes, change='rm tools/group_receipt.py'), (publisher, lanes))
            self.assertFalse(restarts(publisher, lanes, change=edit('writer_admission.py')), (publisher, lanes))
        # Round 4: "use" without tools/merge_by_git is off to both of its readers, so it is not live here either;
        # "shadow" and the lanes' switch do not depend on it.
        for name in readers:
            self.assertFalse(restarts(live, change=edit(name), by_git=False), name)
            self.assertFalse(restarts(f'{live} 200', change=edit(name), by_git=False), name)
            self.assertTrue(restarts(f'shadow {NOW + 3600}', change=edit(name), by_git=False), name)
            self.assertTrue(restarts(None, f'use {NOW + 3600}', change=edit(name), by_git=False), name)
        # A reader changed while Phase B was off restarts the loop once the control is on again.
        self.assertTrue(restarts(None, change=edit('merger_spacing.sh') + f'; echo "{live}" > .github/merger-publisher'))
        # ... and the control turning on alone does not.
        self.assertFalse(restarts(None, change=f'echo "{live}" > .github/merger-publisher'))

    def test_recovery_keeps_to_its_budget_strictly(self):
        # Round 2 nit: the 75 s budget had floors (max(5, ...), max(10, ...)) that let the last calls run past it, into
        # merger_loop.sh's 90 s kill. Now one deadline: every git call gets at most what is left, and none starts after
        # it; recovery then stops with the cursor and the inbox untouched.
        origin, clone = self.journal(700)
        chain = self.git(origin, 'log', '--first-parent', '--format=%H', group_receipt.REF).splitlines()
        inbox, cursor = self.root / 'inbox', self.root / 'cursor'
        real, calls = group_receipt.git, []
        budget = 2.0

        def slow(repo, *args, timeout=25, **options):
            calls.append((args[0], timeout, started + budget - time.monotonic()))
            time.sleep(0.6)
            return real(repo, *args, timeout=timeout, **options)

        cursor.write_text(chain[600] + '\n')
        started = time.monotonic()
        with patch.object(group_receipt, 'git', slow), patch.object(group_receipt, 'DEEP_BUDGET', budget):
            with self.assertRaises(TimeoutError):
                group_receipt.recover(str(clone), inbox, cursor, deep=True)
        self.assertLess(time.monotonic() - started, budget + 0.7)
        for name, timeout, left in calls:
            self.assertLessEqual(timeout, left + 0.05, name)
        self.assertEqual(cursor.read_text().strip(), chain[600])
        self.assertFalse(inbox.exists())
        # With the time it needs it recovers, as before.
        calls.clear()
        self.assertEqual(group_receipt.recover(str(clone), inbox, cursor, deep=True), 0)
        self.assertEqual(cursor.read_text().strip(), chain[0])

    def test_a_cut_off_receipt_record_refuses_the_read(self):
        # Round 2 nit: read_receipts parsed out[end + 1:end + 1 + size] without checking that the record was whole: a
        # final record cut off (fewer bytes than its header, no closing newline) was read as what was there.
        commit = 'a' * 40
        body = json.dumps(dict(version=2, base='1' * 40, tip='2' * 40, lanes=[])).encode()
        whole = f'{"b" * 40} blob {len(body)}\n'.encode() + body + b'\n'
        cut = {
            'no closing newline': whole[:-1],
            'short body': f'{"b" * 40} blob {len(body) + 4}\n'.encode() + body,
            'short body, newline': f'{"b" * 40} blob {len(body) + 1}\n'.encode() + body + b'\n',
            'header only': f'{"b" * 40} blob {len(body)}'.encode(),
            'trailing junk': whole + b'x',
        }
        with patch.object(group_receipt, 'git', lambda *args, **options: whole):
            self.assertEqual(group_receipt.read_receipts('.', [commit], 5), [[]])
        for name, out in cut.items():
            with patch.object(group_receipt, 'git', lambda *args, out=out, **options: out):
                with self.assertRaises(ValueError, msg=name):
                    group_receipt.read_receipts('.', [commit], 5)
        # Two records, the second cut off: refused too (not one receipt read and the other dropped).
        with patch.object(group_receipt, 'git', lambda *args, **options: whole + whole[:-3]):
            with self.assertRaises(ValueError):
                group_receipt.read_receipts('.', [commit, commit], 5)

    def receipts_journal(self, commits, credited):
        """A bare origin whose receipt ref has `commits` receipts: version 1 (one PR member each) at the positions in
        `credited` (1-based), version 2 elsewhere; and a clone. {position: record}."""
        origin = self.root / 'origin.git'
        self.git(self.root, 'init', '-q', '--bare', origin)
        lane = json.dumps(dict(version=2, base='1' * 40, tip='2' * 40, lanes=[]))
        stream, records = [f'blob\nmark :1000000\ndata {len(lane)}\n{lane}'], {}
        for n in range(1, commits + 1):
            blob_mark = 1000000
            if n in credited:
                tip, head = f'{n:040x}', f'{n + 7:040x}'
                body = json.dumps(dict(version=1, base='1' * 40, tip=tip, members=[[str(n), head, tip]]))
                blob_mark = 2000000 + n
                stream.append(f'blob\nmark :{blob_mark}\ndata {len(body)}\n{body}')
                records[n] = f'{n} {head} {tip}'
            message = f'r{n}'
            stream.append(f'commit {group_receipt.REF}\nmark :{n}\ncommitter t <t@t> {1700000000 + n} +0000\n'
                          f'data {len(message)}\n{message}\nM 100644 :{blob_mark} group.json\n')
        subprocess.run(['git', '-C', str(origin), 'fast-import', '--quiet'], input='\n'.join(stream) + '\n',
                       text=True, check=True, timeout=120)
        clone = self.root / 'clone'
        self.git(self.root, 'init', '-q', clone)
        self.git(clone, 'remote', 'add', 'origin', origin.as_uri())
        return origin, clone, records

    def test_deep_recovery_reads_every_receipt_with_one_cat_file(self):
        # Blocker 4: the 2048-deep path ran one `git show` per receipt inside merger_loop.sh's 45 s bound, was killed
        # before it saved its position, and started over every pass. Now: one cat-file for all of them, 90 s bound.
        credited = {3, 400, 513, 1500, 2040}
        origin, clone, records = self.receipts_journal(2048, credited)
        chain = self.git(origin, 'log', '--first-parent', '--format=%H', group_receipt.REF).splitlines()
        inbox, cursor = self.root / 'inbox', self.root / 'cursor'
        cursor.write_text(chain[-1] + '\n')         # (the oldest receipt: 2047 to recover)
        calls = []
        real = group_receipt.git

        def spy(repo, *args, **options):
            calls.append(args[0])
            return real(repo, *args, **options)

        started = time.monotonic()
        with patch.object(group_receipt, 'git', spy):
            self.assertEqual(group_receipt.recover(str(clone), inbox, cursor, deep=True), len(credited))
        took = time.monotonic() - started
        self.assertEqual(calls, ['ls-remote', 'fetch', 'log', 'fetch', 'log', 'cat-file'])
        self.assertEqual(inbox.read_text().splitlines(), [records[n] for n in sorted(credited)])  # (oldest first)
        self.assertEqual(cursor.read_text().strip(), chain[0])
        self.assertLess(took, group_receipt.DEEP_BUDGET)
        # The batched read answers as read_receipt does, commit by commit.
        some = chain[:40] + [chain[2048 - n] for n in sorted(credited)]
        self.assertEqual(group_receipt.read_receipts(str(clone), some, 30),
                         [group_receipt.read_receipt(str(clone), commit) for commit in some])
        with self.assertRaises(ValueError):
            group_receipt.read_receipts(str(clone), [chain[0], '0' * 40], 30)
        # merger_loop.sh: bounded at 90 s (was 45), "deep" only while the writer-receipts switch is live.
        script = (TOOLS / 'merger_loop.sh').read_text()
        self.assertIn('timeout -k 3 90 flock -w 5 "$ROOT/writer-receipt.lock"', script)
        self.assertEqual(group_receipt.RECOVER_BOUND, 90)
        self.assertIn('writer_receipts_recent "$NOW" 0 && RECEIPTS_DEEP=(deep)', script)
        recent = re.search(r'^writer_receipts_recent\(\) \{.*?^}\n', script, re.M | re.S)[0]
        root = self.root / 'switch'
        (root / 'base/.github').mkdir(parents=True)
        for expiry, live, within in ((NOW + 100, True, True), (NOW - 100, False, True), (NOW - 90000, False, False)):
            (root / 'base/.github/merger-writer-receipts').write_text(f'use {expiry}\n')
            for grace, expected in (('0', live), ('', within)):
                result = subprocess.run(['bash', '-c', recent + f'writer_receipts_recent {NOW} {grace}'],
                                        env=dict(os.environ, ROOT=str(root)), timeout=30)
                self.assertEqual(result.returncode == 0, expected, (expiry, grace))
        # The CLI: an older caller (no "deep") gets the base's reads; anything else after the cursor is refused.
        result = subprocess.run([sys.executable, '-I', str(TOOLS / 'group_receipt.py'), 'recover', str(clone),
                                 str(inbox), str(cursor), 'deeper'], capture_output=True, text=True, timeout=60)
        self.assertNotEqual(result.returncode, 0)

    def test_the_guard_reads_go_out_together_and_any_incomplete_one_refuses(self):
        main = '9' * 40
        inflight, peak, lock = [0], [0], threading.Lock()

        def read(members, broken=None):
            with lock:
                inflight[0] += 1
                peak[0] = max(peak[0], inflight[0])
            time.sleep(0.2)
            with lock:
                inflight[0] -= 1
            state = {f'p{m.pr}': dict(number=m.pr, state='OPEN', isDraft=False, baseRefName='main',
                                      headRefOid=m.head) for m in members}
            reply = dict(data=dict(repository=dict(nameWithOwner='f/r', ref=dict(name='main', target=dict(oid=main)),
                                                   **state)))
            if broken is not None and any(m.pr == broken for m in members):
                reply['data']['repository']['ref']['target']['oid'] = '8' * 40
            return reply

        publisher = writer.SolePublisher.__new__(writer.SolePublisher)
        publisher.github_repo = 'f/r'
        members = [writer.Revision(n, f'{n:040x}') for n in range(1, 201)]
        publisher.read = read
        started = time.monotonic()
        eligible = writer.SolePublisher.guard(publisher, main, members, {7})
        self.assertLess(time.monotonic() - started, 1.0)   # (7 reads of 0.2 s, together: one round)
        self.assertEqual(peak[0], 7)
        self.assertEqual(sorted(m.pr for m in eligible), [n for n in range(1, 201) if n != 7])
        publisher.read = lambda members: read(members, broken=150)
        self.assertIsNone(writer.SolePublisher.guard(publisher, main, members, set()))
        peak[0] = 0
        with patch.dict(os.environ, OMA_PUBLISHER_GUARD_READS='1'):
            publisher.read = read
            self.assertEqual(len(writer.SolePublisher.guard(publisher, main, members, set())), 200)
        self.assertEqual(peak[0], 1)


# --- real PostgreSQL ----------------------------------------------------------------------------------------------------
@unittest.skipUnless(DB, 'needs a PostgreSQL database with 028 and 035 (OMA_TEST_HANDOFF_DB=1)')
class WidePublisher(fixture.PublisherTest):

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        if not DB:
            return
        # 036 on top of 035 (idempotent): the limits row a wide publisher plans by.
        subprocess.run(['psql', '-XAtq', '-1', '-v', 'ON_ERROR_STOP=1', '-f',
                        str(REPO / 'supabase/pending-review/036_publisher_widen.sql')], check=True,
                       capture_output=True, timeout=60)

    def setUp(self):
        super().setUp()
        sql('TRUNCATE merger_handoff.credit, merger_handoff.review_file, merger_handoff.attempt, '
            'merger_handoff.review RESTART IDENTITY CASCADE')
        sql('UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL, admit_until = NULL')
        sql('UPDATE merger_handoff.publisher_limits SET in_use = false, stage_members = 1500, credit_stop = 25000')
        if fixture.GIT_VERSION < (2, 44):
            patcher = patch.object(writer, 'local_commits', fixture.compat_local_commits)
            patcher.start()
            self.addCleanup(patcher.stop)
        # main with a catalogue of WIDE + 50 known statements, and WIDE + 50 one-file PR heads on it.
        (self.repo / 'data/catalog.json').write_text(json.dumps({'problems': [
            dict(id=f'known{n}', kind='known', module='Example', decl='Example.target') for n in range(1, WIDE + 51)]}))
        self.git('add', 'data/catalog.json')
        self.git('commit', '-qm', 'catalogue')
        self.main = self.git('rev-parse', 'HEAD')
        self.git('push', '-q', 'origin', f'{self.main}:{writer.MAIN}')
        self.tips = writer.remote_tips(self.repo)
        policy = self.git('rev-parse', f'{self.main}:tools')
        stream = []
        for n in range(1, WIDE + 51):
            path = f'proofs/known{n}.lean'
            stream.append(f'commit refs/heads/pr{n}\nmark :{n}\ncommitter t <t@t> 1765000000 +0000\ndata 7\nproof {n % 10}\n'
                          f'from {self.main}\nM 100644 inline {path}\ndata {len(proof(n).encode())}\n{proof(n)}\n')
        subprocess.run(['git', '-C', str(self.repo), 'fast-import', '--quiet'], input=''.join(stream), text=True,
                       check=True, timeout=120)
        heads = dict(line.split() for line in self.git('for-each-ref', '--format=%(refname:short) %(objectname)',
                                                      'refs/heads/pr*').splitlines())
        self.rows = []
        for n in range(1, WIDE + 51):
            head = heads[f'pr{n}']
            path = f'proofs/known{n}.lean'
            self.rows.append(dict(id=n, pr=n, head=head, path=path, mode='new', checked_base=self.main,
                                  policy_tree=policy, blob=self.git('rev-parse', f'{head}:{path}')))

    # --- helpers ------------------------------------------------------------------------------------------------------
    def start(self, width=WIDE, count=WIDE, transport=None):
        private, order, deadline = self.setup_handoff()
        self.private, self.order, self.deadline = private, order, deadline
        shared = self.root / 'base/.github'
        (shared / 'merger-dedicated-writer').unlink()
        (shared / 'merger-review-order').unlink()
        (shared / 'merger-publisher').write_text(f'use {deadline}' + (f' {width}' if width else '') + '\n')
        self.real_transport = lambda *args: writer.git(private, *args, timeout=150)
        publisher = writer.SolePublisher(
            self.root, order, private, self.github, deadline, self.reader,
            transport=transport or self.real_transport,
            pool=writer.PreparePool(private, 0), clock=writer.PushClock(self.root / 'clock'),
            spacing=lambda: (0, 150), credit=lambda: None)
        self.addCleanup(publisher.heartbeat.stop)
        self.assertEqual(sql(f'SELECT merger_handoff.admission(to_timestamp({deadline}), true)'), 't')
        publisher.observe()
        with writer_admission.persistent():
            for row in self.rows[:count]:
                request = dict(files=[dict(path=row['path'], blob=row['blob'], mode='new')], receipts=[],
                               parents=[row['head']], checked_base=row['checked_base'],
                               policy_tree=row['policy_tree'], queue_row=row['queue_row'])
                at = f"2026-12-13T09:{row['pr'] // 60:02d}:{row['pr'] % 60:02d}Z"
                self.assertEqual(writer_admission.offer(writer_admission.lane_request(
                    'pr', str(row['pr']), row['head'], at, request)), 'acknowledged')
        return publisher

    def reader(self, members, missing=None):
        reply = self.read(members, missing)
        reply['data']['repository']['ref']['target']['oid'] = self.remote_main()
        return reply

    def remote_main(self):
        return writer.git(self.root, 'ls-remote', self.remote.as_uri(), writer.MAIN).split()[0]

    def step_until_turn(self, publisher, passes=4):
        for _ in range(passes):
            turns = publisher.turns
            publisher.step()
            if publisher.turns > turns:
                return True
        return False

    def clock_passed(self, publisher):
        """The push clock's conservative deadline (start + kill + 10 s, kept after an ambiguous transport) has passed."""
        start, end = publisher.clock.read()
        self.assertGreaterEqual(end - start, writer.turn_kill(150, WIDE) + 10)  # (the scaled kill: 300 s)
        publisher.clock.path.write_text(f'{int(time.time()) - 1000}\n')
        publisher.clock.start_path.unlink(missing_ok=True)

    def merged_prs(self, since):
        """PR numbers of the 2-parent merges on main's first-parent chain since `since`, in order."""
        log = writer.git(self.private, 'log', '--first-parent', '--format=%P', f'{since}..{self.remote_main()}',
                         timeout=60)
        heads = {row['head']: row['pr'] for row in self.rows}
        return [heads[parents.split()[1]] for parents in reversed(log.splitlines()) if len(parents.split()) == 2]

    def dispositions(self):
        return dict(line.split('|') for line in sql(
            "SELECT ref_key || '|' || coalesce(disposition, 'undecided') FROM merger_handoff.review "
            "WHERE lane = 'pr';").splitlines())

    # --- the cases ----------------------------------------------------------------------------------------------------
    def test_a_width_200_turn_lands_200_rows_in_one_push(self):
        publisher = self.start()
        before = self.remote_main()
        pushes = []
        real = publisher.transport
        publisher.transport = lambda *args: pushes.append(args) or real(*args)
        self.assertTrue(self.step_until_turn(publisher))
        self.assertEqual(len(pushes), 1)
        self.assertEqual(self.merged_prs(before), list(range(1, WIDE + 1)))  # (rank order, one chain, one push)
        self.assertEqual(set(self.dispositions().values()), {'merged'})
        self.assertEqual(sql("SELECT count(*) FROM merger_handoff.credit WHERE acknowledged_at IS NULL"), str(WIDE))
        # The journal: 7 version-1 segments (6 x 32 + 8), each read by the old 60-member reader.
        journal = writer.remote_tips(self.private)[writer.JOURNAL]
        segments = writer.git(self.private, 'log', '--first-parent', '--format=%H', '-7', journal).splitlines()
        self.assertEqual([len(group_receipt.read_receipt(str(self.private), c)) for c in reversed(segments)],
                         [32] * 6 + [8])
        self.assertFalse((self.root / 'writer-block-main').exists())
        self.assertEqual(json.loads((self.root / 'publisher-status.json').read_text())['last_merges'], WIDE)

    def test_without_a_width_the_turn_stays_60(self):
        publisher = self.start(width=None, count=70)
        before = self.remote_main()
        self.assertTrue(self.step_until_turn(publisher))
        self.assertEqual(self.merged_prs(before), list(range(1, 61)))
        self.assertEqual(list(self.dispositions().values()).count('undecided'), 10)

    def test_a_force_push_of_main_mid_turn_lands_nothing_then_everything_once_on_the_new_main(self):
        publisher = self.start()
        before = self.remote_main()
        # A maintainer force-pushes main (a rewritten tip: the catalogue kept, one more file) while the turn is built.
        rewritten = self.git('commit-tree', self.git('rev-parse', f'{self.main}^{{tree}}'), '-p', f'{self.main}^',
                             '-m', 'maintainer rewrite')  # (a sibling of main: not a fast-forward)
        sent = []

        def force_then_push(*args):
            self.git('push', '-q', '--force', 'origin', f'{rewritten}:{writer.MAIN}')
            sent.append(1)
            return self.real_transport(*args)

        publisher.transport = force_then_push
        self.assertFalse(self.step_until_turn(publisher, passes=1))
        self.assertEqual(sent, [1])
        self.assertEqual(self.remote_main(), rewritten)             # (the lease refused the whole atomic push)
        self.assertIsNotNone(writer.current_plan())
        self.assertTrue((self.root / 'writer-block-main').exists())
        self.assertEqual(set(self.dispositions().values()), {'undecided'})
        publisher.transport = self.real_transport
        sql("UPDATE merger_handoff.publisher SET attempted_at = now() - interval '400 seconds'")  # (past the hold)
        publisher.step()                                             # recover: fenced, released
        self.assertIsNone(writer.current_plan())
        self.clock_passed(publisher)
        self.assertTrue(self.step_until_turn(publisher))
        self.assertEqual(self.merged_prs(rewritten), list(range(1, WIDE + 1)))
        self.assertIn(rewritten, writer.git(self.private, 'log', '--first-parent', '--format=%H',
                                            self.remote_main()).splitlines())
        self.assertNotIn(before, writer.git(self.private, 'log', '--first-parent', '--format=%H',
                                            self.remote_main()).splitlines())  # (main was rewritten)
        self.assertEqual(set(self.dispositions().values()), {'merged'})

    def test_an_ambiguous_push_that_landed_is_confirmed(self):
        def push_then_time_out(*args):
            self.real_transport(*args)
            raise subprocess.TimeoutExpired('git push', 300)

        publisher = self.start(transport=push_then_time_out)
        before = self.remote_main()
        self.assertTrue(self.step_until_turn(publisher))           # (reconciled from the remote: landed)
        self.assertIsNone(writer.current_plan())
        self.assertEqual(self.merged_prs(before), list(range(1, WIDE + 1)))
        self.assertEqual(set(self.dispositions().values()), {'merged'})

    def test_an_ambiguous_push_that_did_not_land_is_fenced_released_and_published_once(self):
        attempts = []

        def time_out(*args):
            attempts.append(1)
            raise subprocess.TimeoutExpired('git push', 300)

        publisher = self.start(transport=time_out)
        before = self.remote_main()
        self.assertFalse(self.step_until_turn(publisher, passes=1))
        self.assertEqual(len(attempts), 1)
        plan = writer.current_plan()
        self.assertEqual(len(plan['members']), WIDE)
        self.assertEqual(self.remote_main(), before)
        owner = writer.remote_tips(self.private)[writer.OWNER]
        publisher.step()                                             # within the hold: fenced, not released
        self.assertIsNotNone(writer.current_plan())
        self.assertNotEqual(writer.remote_tips(self.private)[writer.OWNER], owner)
        # A late copy of the timed-out push now fails its lease on the owner ref: it can never land.
        with self.assertRaises(subprocess.CalledProcessError):
            self.real_transport('push', '--quiet', '--atomic',
                                *(f'--force-with-lease={ref}:{plan[key] or ""}' for ref, key in
                                  ((writer.MAIN, 'main_before'), (writer.JOURNAL, 'journal_before'),
                                   (writer.OWNER, 'owner_before'))), 'origin',
                                *(f'{plan[key]}:{ref}' for ref, key in ((writer.MAIN, 'main_after'),
                                                                        (writer.JOURNAL, 'journal_after'),
                                                                        (writer.OWNER, 'owner_after'))))
        sql("UPDATE merger_handoff.publisher SET attempted_at = now() - interval '400 seconds'")
        publisher.step()
        self.assertIsNone(writer.current_plan())
        publisher.transport = self.real_transport
        self.clock_passed(publisher)
        self.assertTrue(self.step_until_turn(publisher))
        self.assertEqual(self.merged_prs(before), list(range(1, WIDE + 1)))   # (once each)
        self.assertEqual(set(self.dispositions().values()), {'merged'})

    def test_rows_past_the_byte_cap_wait_and_keep_their_rank(self):
        size = len(proof(100).encode())  # (every row's proof has this size)
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES=str(size * 80 + size // 2)):
            publisher = self.start()
            before = self.remote_main()
            self.assertTrue(self.step_until_turn(publisher))
            first = self.merged_prs(before)
            self.assertEqual(first, list(range(1, 81)))
            states = self.dispositions()
            self.assertEqual([states[str(n)] for n in range(81, WIDE + 1)], ['undecided'] * (WIDE - 80))
            self.assertEqual(publisher.byte_waits, WIDE - 80)
            publisher.not_before = 0
            middle = self.remote_main()
            self.assertTrue(self.step_until_turn(publisher))
            self.assertEqual(self.merged_prs(middle), list(range(81, 161)))
        publisher.not_before = 0
        last = self.remote_main()
        self.assertTrue(self.step_until_turn(publisher))
        self.assertEqual(self.merged_prs(last), list(range(161, WIDE + 1)))

    def test_rollback_with_200_rows_pending(self):
        publisher = self.start()
        publisher.prepare(WIDE)                                      # (selected and checked, not yet pushed)
        (self.root / 'base/.github/merger-publisher').unlink()      # the switch off: drain
        self.assertIsNone(publisher.step())
        self.assertEqual(set(self.dispositions().values()), {'retry'})
        self.assertFalse((self.root / 'writer-block-main').exists())
        self.assertEqual(sql('SELECT admit_until IS NULL OR admit_until <= now() FROM merger_handoff.publisher'), 't')
        self.assertEqual(sql('SELECT (l).stage_members FROM (SELECT merger_handoff.effective_limits() l) s'), '64')
        # 036's rollback: 035's limits again (and 036's again after it: both idempotent).
        rollback = REPO / 'supabase/pending-review/036_publisher_widen_rollback.sql'
        for _ in range(2):
            subprocess.run(['psql', '-XAtq', '-1', '-v', 'ON_ERROR_STOP=1', '-f', str(rollback)], check=True,
                           capture_output=True, timeout=60)
        self.assertEqual(sql('SELECT stage_members || \' \' || credit_stop FROM merger_handoff.publisher_limits'),
                         '500 5000')
        self.assertEqual(sql("SELECT count(*) FROM merger_handoff.schema_version WHERE migration = '036'"), '0')

    def test_rollback_with_a_staged_200_row_attempt_keeps_the_barrier_until_resolved(self):
        publisher = self.start(transport=lambda *args: (_ for _ in ()).throw(subprocess.TimeoutExpired('push', 300)))
        self.assertFalse(self.step_until_turn(publisher, passes=1))
        self.assertIsNotNone(writer.current_plan())
        (self.root / 'base/.github/merger-publisher').unlink()
        self.assertEqual(publisher.step(), 10)                      # admission closed, attempt held
        block = self.root / 'writer-block-main'
        self.assertTrue(block.exists())
        self.assertEqual(set(self.dispositions().values()), {'undecided'})
        sql("UPDATE merger_handoff.publisher SET attempted_at = now() - interval '400 seconds'")
        publisher.step()                                             # released
        self.assertIsNone(writer.current_plan())
        self.assertTrue(block.exists())
        self.assertIsNone(publisher.step())                          # drained: all 200 back to review
        self.assertEqual(set(self.dispositions().values()), {'retry'})
        self.assertFalse(block.exists())

    def test_a_wide_control_on_a_store_without_036_plans_what_stage_accepts(self):
        sql('UPDATE merger_handoff.publisher_limits SET stage_members = 500')
        publisher = self.start(count=1)
        self.assertEqual(publisher.member_limit(WIDE), 500)
        self.assertEqual(publisher.member_limit(60), 500)
        sql('UPDATE merger_handoff.publisher_limits SET stage_members = 1500')
        self.assertEqual(publisher.member_limit(WIDE), 1500)

    def site_item(self, k, prefix='bulk'):
        files = [dict(path=f'proofs/{prefix}{k}_{i}.lean', blob=f'{k:02x}{i:02x}'.ljust(40, '0'), mode='new')
                 for i in range(3)]
        receipts = [dict(seq=k * 10 + i, path=f['path'], handle='alice', entry=f'{k * 10 + i:064x}', blob=f['blob'],
                         claim=f'c{k}') for i, f in enumerate(files)]
        message = (f'[site] 3 files (claim c{k})\n\n'
                   + ''.join(f"Receipt: {r['seq']} {r['path']} alice {r['entry']}\n" for r in receipts)
                   + 'Submitted-by: alice (agent: a; model: m)')
        request = dict(files=files, receipts=receipts, parents=[], checked_base=self.main, commit='a' * 40,
                       message=message, claim=f'c{k}', objects_ref=f'refs/tags/oma-lane/site/c{k}/aaaaaaaaaaaa')
        return writer_admission.lane_request('site', f'c{k}', f'{k:040x}', '2026-12-13T10:00:00Z', request)

    def site_rows(self):
        return int(sql("SELECT count(*) FROM merger_handoff.review WHERE lane = 'site'"))

    def test_offer_site_bulk_offers_many_sets_in_one_transaction(self):
        sql(f"SELECT merger_handoff.admission(to_timestamp({int(time.time()) + 300}), true)")
        items = [self.site_item(k) for k in range(1, 6)]
        statements = []
        real = writer_admission.store

        def spy(query, **options):
            statements.append(query)
            return real(query, **options)

        with patch.object(writer_admission, 'store', spy):
            self.assertEqual(writer_admission.offer_site_bulk(items), ['acknowledged'] * 5)
            self.assertEqual(len(statements), 1)
            self.assertIn('BEGIN;', statements[0])
            again = writer_admission.offer_site_bulk(items)       # (idempotent: the same rows, answered again)
            self.assertEqual(len(again), 5)
            self.assertTrue(set(again) <= {'acknowledged', 'conflict'}, again)
        self.assertEqual(self.site_rows(), 15)
        for k in range(1, 6):
            self.assertEqual(sql(f"SELECT merger_handoff.outcome('site', 'c{k}', '{k:040x}')"), 'pending')
        # Each set is all-or-nothing on its own: with room for 2 more rows, every 3-row set is refused whole.
        sql("UPDATE merger_handoff.publisher_limits SET pending = 17")
        answers = writer_admission.offer_site_bulk([self.site_item(k, 'more') for k in range(11, 14)])
        self.assertEqual(answers, ['full'] * 3)
        self.assertEqual(self.site_rows(), 15)
        sql("UPDATE merger_handoff.publisher_limits SET pending = 18")
        answers = writer_admission.offer_site_bulk([self.site_item(k, 'more') for k in range(11, 14)])
        self.assertEqual(answers, ['acknowledged', 'full', 'full'])
        self.assertEqual(self.site_rows(), 18)
        sql("UPDATE merger_handoff.publisher_limits SET pending = 20000")
        with self.assertRaises(ValueError):
            writer_admission.offer_site_bulk([dict(items[0], lane='batch')])
        with self.assertRaises(ValueError):
            writer_admission.offer_site_bulk([])


def load_tests(loader, tests, pattern):
    # Only this module's tests: the fixture's own tests (inherited from PublisherTest) run in test_writer_publish.py.
    suite = unittest.TestSuite()
    for case in (ParserAgreement, Mechanics, WidePublisher):
        suite.addTests(case(name) for name in sorted(vars(case)) if name.startswith('test_'))
    return suite


if __name__ == '__main__':
    unittest.main()
