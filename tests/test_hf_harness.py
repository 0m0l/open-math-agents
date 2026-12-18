"""tools/hf/lts_batch_check.py witness mode (DESIGN.md H1, H3-H6): the pure-Python parts, and the observation contract
against the real tools/hf/hf_witness.py. No network, Lean, HF or real key: synthetic one-use keys, as in
tests/test_hf_signer.py. Run: python3 -m pytest tests/test_hf_harness.py (or python3 -I tests/test_hf_harness.py)."""
import json
import os
from pathlib import Path
import re
import runpy
import stat
import subprocess as sp
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / 'tools'
H = runpy.run_path(str(TOOLS / 'hf' / 'lts_batch_check.py'))
S = runpy.run_path(str(Path(__file__).resolve().with_name('test_hf_signer.py')))
W = S['W']  # tools/hf/hf_witness.py
sha, blob, enc = S['sha'], S['blob'], S['enc']
AS_ROOT = os.geteuid() == 0


def tree(base, spec):
    """spec: {relative path: bytes (file) | None (dir)}"""
    for rel, data in spec.items():
        p = Path(base) / rel
        if data is None:
            p.mkdir(parents=True, exist_ok=True)
        else:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)


class Pure(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name)

    def test_h1_key_is_popped_and_required(self):
        env = dict(PATH='/bin', LTS_WITNESS_KEY='k')
        self.assertEqual(H['take_witness_key'](env, True), 'k')
        self.assertNotIn('LTS_WITNESS_KEY', env)  # no child can inherit it
        with self.assertRaises(SystemExit):  # --witness without the secret
            H['take_witness_key'](dict(PATH='/bin'), True)
        env = dict(LTS_WITNESS_KEY='k')
        with self.assertRaises(SystemExit):  # a key in a job that is not a witness job
            H['take_witness_key'](env, False)
        self.assertNotIn('LTS_WITNESS_KEY', env)
        self.assertIsNone(H['take_witness_key'](dict(PATH='/bin'), False))

    def test_controls_are_the_witness_and_gate_names(self):
        self.assertEqual(H['CONTROL'], W['CONTROL'])
        self.assertEqual(H['POSITIVE'], W['POSITIVE'])

    def test_h5_control_pins(self):
        pos, neg = b'positive\n', H['NEGATIVE_BODY']
        pins = H['control_pins'](pos, neg)
        self.assertEqual(pins, {W['CONTROL'][0]: [blob(pos), sha(pos)], W['CONTROL'][1]: [blob(neg), sha(neg)]})
        H['check_control_pins'](dict(base='1' * 40, controls=json.loads(json.dumps(pins))), pos, neg)
        for ctx in (dict(), dict(controls={}), dict(controls=dict(pins, **{W['CONTROL'][1]: [blob(b'x'), sha(b'x')]})),
                    dict(controls=H['control_pins'](pos, b'truncated'))):
            with self.assertRaises(SystemExit):
                H['check_control_pins'](ctx, pos, neg)

    def test_h5_negative_control_shape(self):
        """It must reach check.sh and the replay: no banned token for lint, the positive's import, the lint theorem
        form, and a proof that only the upstream (sorry) declaration provides."""
        text = H['NEGATIVE_BODY'].decode()
        self.assertTrue(text.startswith('import FormalConjectures.ErdosProblems.\u00ab501\u00bb\n'))
        self.assertIsNone(re.search(r'\b(sorry|admit|axiom|native_decide|decide)\b', text))
        self.assertRegex(text, r'\btheorem\s+OMA\.solution\s*:\s*type_of%\s*@Erdos501\.erdos_501\.variants\.'
                               r'gladysz_size2\s*:=')
        positive = ROOT / H['POSITIVE']
        if positive.exists():
            self.assertEqual(text.split('\n')[0], positive.read_text().split('\n')[0])

    @unittest.skipUnless((TOOLS / 'lint.py').exists() and (ROOT / 'data' / 'catalog.json').exists(),
                         'needs tools/lint.py and data/catalog.json')
    def test_h5_negative_control_passes_lint(self):
        """Lint lets it through (so check.sh compiles it and writes an olean); the axiom audit and the replay are
        what must refuse it (sorryAx through the upstream declaration)."""
        root = self.d / 'root'
        (root / 'proofs').mkdir(parents=True)
        os.symlink(TOOLS, root / 'tools')
        os.symlink(ROOT / 'data', root / 'data')
        (root / H['POSITIVE']).write_bytes(H['NEGATIVE_BODY'])
        r = sp.run([sys.executable, '-I', 'tools/lint.py', H['POSITIVE'], 'data/catalog.json'], cwd=root,
                   capture_output=True, text=True, timeout=120)
        lint = json.loads(r.stdout)
        self.assertEqual((r.returncode, lint['ok'], lint['errors']), (0, True, []), r.stdout + r.stderr)
        self.assertEqual((lint['file'], lint['theorem'], lint['imports']),
                         (H['POSITIVE'], 'OMA.solution', 'FormalConjectures.ErdosProblems.\u00ab501\u00bb'))

    def test_witness_items_are_campaign_cases(self):
        body = b'import Mathlib\ntheorem T : True := trivial\n'
        cases = {'7': dict(pr=7, head='a' * 40, old=None, files=[['proofs/P.lean', blob(body), sha(body)]])}
        it = H['witness_items'](cases, [dict(pr=7, path='proofs/P.lean', body_file='/x')])
        self.assertEqual(it, [dict(pr='7', path='proofs/P.lean', body_file='/x', sha256=sha(body), git_oid=blob(body))])
        for bad in ([dict(pr=8, path='proofs/P.lean', body_file='/x')],
                    [dict(pr=7, path='proofs/Q.lean', body_file='/x')],
                    [dict(pr=7, path='proofs/P.lean', body_file='/x', sha256='0' * 64)],
                    [dict(pr=7, path='proofs/P.lean', body_file='/x')] * 2,
                    [dict(path='proofs/P.lean', body_file='/x')]):
            with self.assertRaises(SystemExit):
                H['witness_items'](cases, bad)

    def test_h4_merged_module_names_follow_oma_stage(self):
        mm = H['merged_module']
        self.assertEqual(mm('statements/erdos-12.lean'), ('OMAStatements', 'S_erdos_12'))
        self.assertEqual(mm("reductions/mo-1.R2.lean"), ('OMAReductions', 'R_mo_1_R2'))
        self.assertEqual(mm("statements/Erd\u0151s'x.lean"), ('OMAStatements', 'S_Erd_s_x'))  # ASCII only
        for p in ('proofs/x.lean', 'statements/a/b.lean', 'statements/x.txt'):
            self.assertIsNone(mm(p))

    def test_h4_case_deps_are_pinned_prebuilt_files(self):
        dp = self.d / 'deps'
        s1, s2 = b'import Mathlib\ndef A : Prop := True\n', b'import OMAStatements.S_a\ndef B : Prop := A\n'
        tree(dp, {'OMAStatements/S_a.lean': s1, 'OMAReductions/R_b_R1.lean': s2,
                  '.lake/build/lib/lean/OMAStatements/S_a.olean': b'olean a',
                  '.lake/build/lib/lean/OMAReductions/R_b_R1.olean': b'olean b'})
        files = [['proofs/p.lean', '0' * 40, '0' * 64], ['statements/a.lean', blob(s1), sha(s1)],
                 ['reductions/b.R1.lean', blob(s2), sha(s2)]]
        deps, why = H['case_deps'](files, dp)
        self.assertIsNone(why)
        self.assertEqual(deps, [
            dict(source=str(dp / 'OMAStatements/S_a.lean'), olean=str(dp / '.lake/build/lib/lean/OMAStatements/S_a.olean')),
            dict(source=str(dp / 'OMAReductions/R_b_R1.lean'),
                 olean=str(dp / '.lake/build/lib/lean/OMAReductions/R_b_R1.olean'))])
        self.assertEqual(H['case_deps'](files[:1], dp), ([], None))  # no files[1:]: no deps
        self.assertIsNone(H['case_deps'](files[:1] + [['statements/a.lean', blob(b'x'), sha(b'x')]], dp)[0])
        self.assertIsNone(H['case_deps'](files[:1] + [['statements/zz.lean', blob(s1), sha(s1)]], dp)[0])
        os.unlink(dp / '.lake/build/lib/lean/OMAStatements/S_a.olean')
        os.symlink(dp / '.lake/build/lib/lean/OMAReductions/R_b_R1.olean', dp / '.lake/build/lib/lean/OMAStatements/S_a.olean')
        self.assertIsNone(H['case_deps'](files, dp)[0])  # a link is not a prebuilt olean

    def test_h6_search_path(self):
        dp, pk, tc = self.d / 'deps', self.d / 'fc/.lake/packages', self.d / 'elan/toolchains/v4'
        tree(self.d, {'deps/.lake/build/lib/lean': None, 'fc/.lake/packages/mathlib/.lake/build/lib/lean': None,
                      'fc/.lake/packages/batteries/.lake/build/lib/lean': None, 'elan/toolchains/v4/lib/lean': None})
        os.symlink(pk, dp / '.lake/packages')
        lib = lambda p: str(p / '.lake/build/lib/lean')
        lp = os.pathsep.join([lib(dp), lib(dp / '.lake/packages/mathlib'), lib(dp / '.lake/packages/batteries'),
                              lib(dp / '.lake/packages/plausible'), lib(dp)])
        got = H['search_path'](lp, str(tc / 'lib/lean'), [dp, pk, tc])
        # links resolved, absent entries (plausible, as Cli's in the real cache) dropped, no toolchain lib/lean: the
        # witness's replay adds it itself (LEAN_SYSROOT), once
        self.assertEqual(got, [os.path.realpath(x) for x in (lib(dp), lib(pk / 'mathlib'), lib(pk / 'batteries'))])
        self.assertEqual(H['search_path'](str(tc / 'lib/lean') + os.pathsep + lib(dp), str(tc / 'lib/lean'),
                                          [dp, pk, tc]), [os.path.realpath(lib(dp))])
        for bad in ('relative/lib/lean', '/usr/lib', str(self.d)):
            with self.assertRaises(SystemExit):
                H['search_path'](lib(dp) + os.pathsep + bad, str(tc / 'lib/lean'), [dp, pk, tc])

    def test_h6_replay_config(self):
        roots = ['/w/deps/.lake/build/lib/lean', '/w/fc/.lake/packages/mathlib/.lake/build/lib/lean']
        cfg = H['replay_config'](sys.executable, roots, '/w/elan/toolchains/v4', timeout=600)
        # exactly the keys hf_witness.py accepts: no argv, env, cwd or sandbox switch (the witness builds those)
        self.assertEqual(set(cfg), W['REPLAY_CONFIG'])
        self.assertEqual(cfg, dict(python=os.path.realpath(sys.executable), toolchain='/w/elan/toolchains/v4',
                                   search_path=roots, timeout=600, nproc=64))

    def test_configure_lakefile_is_check_sh_configure_library(self):
        lake = '[package]\nname = "fc"\n'
        once = H['configure_lakefile'](lake, 'OMAStatements')
        self.assertIn('[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\nleanOptions = { autoImplicit = '
                      'true, relaxedAutoImplicit = true }\n', once)
        self.assertEqual(H['configure_lakefile'](once, 'OMAStatements'), once)
        old = lake + '\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n'
        self.assertIn('globs = ["OMAReductions.+"]\nleanOptions', H['configure_lakefile'](old, 'OMAReductions'))
        check = TOOLS / 'check.sh'
        if check.exists():  # byte parity with the snippet check.sh runs itself
            src = check.read_text()
            snippet = re.search(r"configure_library\(\) \{.*?python3 -I -c '(.*?)' \"\$library\"", src, re.S).group(1)
            for text, lib in ((lake, 'OMAStatements'), (old, 'OMAReductions'), (once, 'OMAStatements')):
                d = self.d / ('lk' + str(abs(hash(text + lib))))
                d.mkdir()
                (d / 'lakefile.toml').write_text(text)
                sp.run([sys.executable, '-I', '-c', snippet, lib], cwd=d, check=True)
                self.assertEqual((d / 'lakefile.toml').read_text(), H['configure_lakefile'](text, lib))

    @unittest.skipUnless(AS_ROOT, 'chown needs root')
    def test_h3_make_read_only_satisfies_the_witness(self):
        dp = Path(tempfile.mkdtemp(dir='/tmp', prefix='lts-deps-'))
        self.addCleanup(sp.run, ['rm', '-rf', str(dp)])
        outside = self.d / 'outside'
        outside.write_bytes(b'x')
        outside.chmod(0o666)
        tree(dp, {'.lake/build/lib/lean/OMAStatements/S_a.olean': b'o', '.lake/build/lib/lean/X.olean': b'o',
                  '.lake/build/bin/tool': b'#!/bin/sh\n'})
        os.symlink(outside, dp / '.lake/build/lib/lean/link')
        for d, dirs, files in os.walk(dp):
            for n in dirs + files:
                os.lchown(os.path.join(d, n), 50001, 50001)
        os.chmod(dp / '.lake/build/lib/lean', 0o777)
        os.chmod(dp / '.lake/build/lib/lean/X.olean', 0o666)
        os.chmod(dp / '.lake/build/bin/tool', 0o6775)
        root = str(dp / '.lake/build/lib/lean')
        with self.assertRaises(W['WitnessError']):
            W['trusted_dir'](root)
        H['make_read_only'](dp)
        for d, dirs, files in os.walk(dp):
            for n in [''] + dirs + files:
                st = os.lstat(os.path.join(d, n))
                self.assertEqual(st.st_uid, 0)
                if not stat.S_ISLNK(st.st_mode):
                    self.assertEqual(stat.S_IMODE(st.st_mode) & 0o7022, 0)
        self.assertEqual(stat.S_IMODE(os.stat(dp / '.lake/build/bin/tool').st_mode), 0o755)
        self.assertEqual(stat.S_IMODE(os.stat(dp / '.lake/build/lib/lean/X.olean').st_mode), 0o644)
        self.assertEqual(stat.S_IMODE(outside.stat().st_mode), 0o666)  # a link is not followed
        os.unlink(dp / '.lake/build/lib/lean/link')
        self.assertEqual(W['trusted_dir'](root), os.path.realpath(root))


class FakeClient:
    def __init__(self, answers=None, fail=False):
        self.calls, self.fail, self.answers = [], fail, answers or {}

    def call(self, **req):
        self.calls.append(req)
        if self.fail:
            raise W['WitnessError']('witness exited (3)')
        return self.answers.get(req['op'], dict(ok=True, positive=True))


class HarnessSide(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name)
        saved = {k: H['WITNESS'][k] for k in ('on', 'client', 'dead', 'deps', 'cases')}
        self.addCleanup(H['WITNESS'].update, saved)
        self.stmt = b'import Mathlib\ndef A : Prop := True\n'
        self.body = b'import OMAStatements.S_a\ntheorem OMA.solution : True := trivial\n'
        H['WITNESS'].update(on=True, dead=None, deps=self.d / 'deps', cases={'5': dict(
            pr=5, head='a' * 40, old=None, files=[['proofs/q.lean', blob(self.body), sha(self.body)],
                                                  ['statements/a.lean', blob(self.stmt), sha(self.stmt)]])})
        tree(self.d / 'deps', {'OMAStatements/S_a.lean': self.stmt, '.lake/build/lib/lean/OMAStatements/S_a.olean': b'o'})
        self.lane = self.d / 'w0'
        tree(self.lane, {'root/proofs/q.lean': self.body, 'out/lint.json': b'{}'})

    def test_h4_lint_json_is_kept_from_the_lint_phase(self):
        self.assertTrue(H['keep_lint'](self.lane))
        self.assertTrue((self.lane / 'obs/lint.json').is_file() and not (self.lane / 'out/lint.json').exists())
        self.assertEqual(stat.S_IMODE((self.lane / 'obs').stat().st_mode), 0o700)
        tree(self.lane, {'out/x': b'{}'})
        os.symlink(self.lane / 'out/x', self.lane / 'out/lint.json')
        self.assertFalse(H['keep_lint'](self.lane))  # a link left by the lint uid is not moved
        os.unlink(self.lane / 'out/lint.json')
        os.link(self.lane / 'out/x', self.lane / 'out/lint.json')
        self.assertFalse(H['keep_lint'](self.lane))  # nor a second link

    def test_h4_observe_sends_body_lint_verdict_olean_and_deps(self):
        H['keep_lint'](self.lane)
        H['WITNESS']['client'] = c = FakeClient()
        rec = {}
        H['observe_case'](dict(pr='5', path='proofs/q.lean'), rec, self.lane)
        self.assertEqual((rec['witness'], rec['pr']), ('positive', '5'))  # pr also on a solo retry's record
        (req,) = c.calls
        self.assertEqual((req['op'], req['pr']), ('observe', '5'))
        self.assertEqual(req['obs'], dict(body=str(self.lane / 'root/proofs/q.lean'), lint=str(self.lane / 'obs/lint.json'),
                                          verdict=str(self.lane / 'out/verdict.json'),
                                          olean=str(self.lane / 'out/sub.olean'),
                                          deps=[dict(source=str(self.d / 'deps/OMAStatements/S_a.lean'),
                                                     olean=str(self.d / 'deps/.lake/build/lib/lean/OMAStatements/S_a.olean'))]))

    def test_keep_lint_copies_the_lint_the_witness_hashed(self):
        H['keep_lint'](self.lane)
        H['WITNESS']['client'] = FakeClient()
        keep = self.d / 'keep'
        keep.mkdir()
        H['WITNESS']['keep'] = str(keep)
        self.addCleanup(H['WITNESS'].pop, 'keep', None)
        H['observe_case'](dict(pr='5', path='proofs/q.lean'), {}, self.lane)
        self.assertEqual((keep / '5.json').read_bytes(), (self.lane / 'obs/lint.json').read_bytes())

    def test_h4_unobservable_cases_are_left_to_the_witness_as_missing(self):
        H['WITNESS']['client'] = c = FakeClient()
        H['observe_case'](dict(pr='5', path='proofs/q.lean'), {}, self.lane)  # lint gave no lint.json
        H['keep_lint'](self.lane)
        os.unlink(self.d / 'deps/.lake/build/lib/lean/OMAStatements/S_a.olean')
        H['observe_case'](dict(pr='5', path='proofs/q.lean'), {}, self.lane)  # its statement was not prebuilt
        self.assertEqual(c.calls, [])

    def test_witness_failure_is_fatal_and_sticky(self):
        H['keep_lint'](self.lane)
        H['WITNESS']['client'] = c = FakeClient(fail=True)
        with self.assertRaises(H['WitnessDown']):
            H['observe_case'](dict(pr='5', path='proofs/q.lean'), {}, self.lane)
        c.fail = False
        with self.assertRaises(H['WitnessDown']):  # no lane talks to it again
            H['witness_call'](op='finish')
        self.assertEqual(len(c.calls), 1)
        H['WITNESS'].update(dead=None, client=FakeClient(answers=dict(observe=dict(ok=False))))
        with self.assertRaises(H['WitnessDown']):
            H['observe_case'](dict(pr='5', path='proofs/q.lean'), {}, self.lane)

    def test_hook_runs_before_the_lane_is_removed_and_its_failure_is_not_a_verdict(self):
        """check_one: a WitnessDown from the hook propagates (never a 'fault' verdict), and the lane is removed."""
        seen = {}
        item = dict(path='proofs/q.lean', body_file=str(self.d / 'nope.lean'))

        def hook(rec, Wl):
            seen['lane'] = Wl
            seen['exists'] = Wl.exists()
            raise H['WitnessDown']('stop')

        class Ctx:
            work = self.d / 'lanes'
            toolchain = mathlib_rev = fc_commit = main_commit = checker_digest = 'x'
        with self.assertRaises(H['WitnessDown']):
            H['check_one'](Ctx, item, 3, hook=hook)
        self.assertTrue(seen['exists'])
        self.assertFalse(seen['lane'].exists())


class Contract(S['Fixture']):
    """The harness's observation, deps and replay config, fed to the real witness (fake replay, as test_hf_signer)."""

    def lane(self, name, path, data, verdict='accepted', olean='ok', lint_extra=None):
        Wl = self.d / name
        lint = dict(dict(ok=True, errors=[], type='proof', file=path, imports='Mathlib', target='type_of% @T',
                         theorem=path.split('/')[-1][:-5] + '.proof'), **(lint_extra or {}))
        reason = 'kernel accepted; axioms within propext' if verdict == 'accepted' else 'axioms: sorryAx'
        tree(Wl, {'root/' + path: data, 'out/lint.json': enc(lint),
                  'out/verdict.json': json.dumps(dict(lint, verdict=verdict, reason=reason, log='')).encode(),
                  'out/sub.olean': olean.encode() + b'\n' + os.urandom(32)})
        self.assertTrue(H['keep_lint'](Wl))
        return Wl

    def test_h4_h5_h6_observations_are_what_the_witness_reads(self):
        dp = self.d / 'deps'
        stmt = b'import Mathlib\ndef S : Prop := True\n'
        tree(dp, {'OMAStatements/S_s.lean': stmt, '.lake/build/lib/lean/OMAStatements/S_s.olean': b'olean s',
                  '.lake/build/lib/lean/Mathlib.olean': b'mathlib olean'})  # lint's `imports` of case 42
        for d, dirs, files in os.walk(dp):
            for n in [''] + dirs + files:
                os.chmod(os.path.join(d, n), 0o755 if n in dirs or not n else 0o644)
        self.replay['search_path'] = [str(dp / '.lake/build/lib/lean')]
        self.cases['44'] = dict(self.cases['44'], files=self.cases['44']['files'] + [['statements/s.lean', blob(stmt),
                                                                                      sha(stmt)]])
        self.context['oleans']['OMAStatements.S_s'] = sha(b'olean s')  # H3: pinned by the campaign builder
        self.recampaign()
        w = self.witness()
        pos, neg = W['CONTROL']
        # H5: the controls, staged at the positive's path, without deps
        self.assertTrue(w.control(pos, H['observation'](self.lane('c0', W['POSITIVE'], b'good'), W['POSITIVE'], None)))
        self.assertFalse(w.control(neg, H['observation'](
            self.lane('c1', W['POSITIVE'], b'bad', verdict='rejected', olean='axiom'), W['POSITIVE'], None)))
        # H4: a case with no files[1:], and one with a prebuilt statement
        name, data = self.bodies['42']
        self.assertTrue(w.observe('42', H['observation'](self.lane('l42', name, data), name, None)))
        name, data = self.bodies['44']
        deps, why = H['case_deps'](self.cases['44']['files'], dp)
        self.assertIsNone(why)
        self.assertTrue(w.observe('44', H['observation'](
            self.lane('l44', name, data, lint_extra=dict(imports='OMAStatements.S_s')), name, deps)))
        self.assertEqual(w.records['44']['deps'], [['statements/s.lean', sha(b'olean s')]])
        self.assertEqual(w.records['44']['statement'], ['OMAStatements.S_s', sha(b'olean s')])
        part, records = w.finish()
        self.assertEqual([r['observed'] for r in records], ['positive', 'missing', 'positive'])

    def test_h6_replay_config_is_accepted_by_the_witness(self):
        cfg = H['replay_config'](sys.executable, [str(self.lib)], str(self.toolchain), timeout=30)
        w = W['Witness'](self.witness_signer, self.raw, self.context, self.runtime, cfg, clock=lambda: self.now - 100)
        self.assertEqual(w.roots, [os.path.realpath(self.lib)])
        self.assertEqual(w.search, [os.path.realpath(self.lib), os.path.join(w.toolchain, 'lib', 'lean')])
        # the runtime must measure python3 (and lean, lts_sandbox.py, hf_replay.lean)
        bare = dict(self.runtime, files={k: v for k, v in self.runtime['files'].items() if k != 'python3'})
        with self.assertRaisesRegex(W['WitnessError'], 'python3'):
            W['Witness'](self.witness_signer, self.raw, self.context, bare, cfg, clock=lambda: self.now - 100)


if __name__ == '__main__':
    unittest.main()
