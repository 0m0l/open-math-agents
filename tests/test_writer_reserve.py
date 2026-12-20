"""tools/writer_publish.py's side of the final reservation of a path (tools/path_reserve.sh): the switch read on main,
and which rows a refused reservation holds (a site row's own landing carries its receipt, path#seq)."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

TOOLS = Path(__file__).resolve().parents[1] / 'tools'
sys.path.insert(0, str(TOOLS))
import writer_publish as writer


def until(s=2700):
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(time.time() + s))


class SwitchTest(unittest.TestCase):
    def test_switch_on_main(self):
        with TemporaryDirectory() as d:
            run = lambda *a: subprocess.run(['git', '-C', d, *a], check=True, capture_output=True, text=True).stdout.strip()
            run('init', '-q', '-b', 'main')
            run('config', 'user.email', 't@example.com')
            run('config', 'user.name', 't')
            Path(d, 'a').write_text('a\n')
            run('add', '.')
            run('commit', '-qm', 'a')
            self.assertFalse(writer.path_reserve_on(d, 'main'))        # absent: off
            for text, on in (('on\n', True), ('on 9999999999\n', True), ('on 1000000000\n', False), ('off\n', False),
                             ('on x\n', False), ('\n', False)):
                Path(d, '.github').mkdir(exist_ok=True)
                Path(d, '.github/path-reserve').write_text(text)
                run('add', '.')
                run('commit', '-qm', text.strip() or 'empty', '--allow-empty')
                self.assertEqual(writer.path_reserve_on(d, 'main'), on, text)
            # (the a4ebb677 review, P1 3: main or the file cannot be read: None, which the callers hold on, never off)
            self.assertIsNone(writer.path_reserve_on(d, 'no-such-commit'))
            self.assertIsNone(writer.path_reserve_on(str(Path(d) / 'no-repo'), 'main'))


class ReserveTest(unittest.TestCase):
    def setUp(self):
        self.dir = TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.ans, self.log = Path(self.dir.name, 'ans.json'), Path(self.dir.name, 'log')
        env = {'OMA_PATH_RESERVE_ANSWER': str(self.ans), 'OMA_PATH_RESERVE_LOG': str(self.log)}
        p = patch.dict(os.environ, env)
        p.start()
        self.addCleanup(p.stop)

    def answer(self, results):
        self.ans.write_text(json.dumps({'ok': True, 'required': True, 'reserved': True, 'until': until(),
                                        'results': results}))

    def test_held_rows(self):
        pr = {'lane': 'batch', 'files': [{'path': 'proofs/a.lean'}, {'path': 'proofs/b.lean'}]}
        site = {'lane': 'site', 'ref_key': 'c12:60', 'path': 'proofs/c.lean'}
        other = {'lane': 'batch', 'path': 'proofs/d.lean'}
        self.answer({'proofs/a.lean': {'ok': True}, 'proofs/b.lean': {'ok': False, 'by': 'receipt 61'},
                     'proofs/c.lean': {'ok': True}, 'proofs/d.lean': {'ok': True}})
        held, answered = writer.reserve_paths([pr, site, other])
        self.assertTrue(answered)
        self.assertEqual(held, [pr])
        req = json.loads(self.log.read_text().splitlines()[0])
        self.assertEqual(req['holder'], 'publisher')
        self.assertEqual(sorted(req['items'], key=lambda i: i['path']),
                         [{'path': 'proofs/a.lean'}, {'path': 'proofs/b.lean'}, {'path': 'proofs/c.lean', 'seq': 60},
                          {'path': 'proofs/d.lean'}])
        self.answer({p: {'ok': True} for p in ('proofs/a.lean', 'proofs/b.lean', 'proofs/c.lean', 'proofs/d.lean')})
        self.assertEqual(writer.reserve_paths([pr, site, other]), ([], True))

    def test_no_answer_holds_everything(self):
        self.ans.unlink(missing_ok=True)
        self.assertEqual(writer.reserve_paths([{'lane': 'batch', 'path': 'proofs/a.lean'}]), ([], False))
        self.ans.write_text('not json')
        self.assertEqual(writer.reserve_paths([{'lane': 'batch', 'path': 'proofs/a.lean'}]), ([], False))
        self.answer({})                                                    # a path not answered
        self.assertEqual(writer.reserve_paths([{'lane': 'batch', 'path': 'proofs/a.lean'}]), ([], False))


if __name__ == '__main__':
    unittest.main()
