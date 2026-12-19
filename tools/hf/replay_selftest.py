#!/usr/bin/env python3
"""tools/hf/replay_selftest.py: DESIGN.md D6. One HF Job (cpu-upgrade, bucket Left-To-Solve/lean-audit-staging at /store,
read-only; no token, no key, no secret) that compiles hf_replay.lean on the pinned toolchain and replays known cases.
check.sh is simulated as fooled (always "accepted"), so every rejection here comes from the witness's own replay.
The replays run exactly as the witness runs them (hf_witness.replay_command / replay_env, DESIGN.md H6): the
toolchain's own `lean --run hf_replay.lean`, no lake, an explicit LEAN_PATH and LEAN_SYSROOT, an empty working
directory. The selftest only uses `lake` to build the cache's modules and the fixtures, and to learn the package
lib directories that become the search path (each one is also checked with hf_witness.trusted_dir and reported).

Each case states two expectations, and both must hold:
  replay  'ok'     replayed, guard ok, axioms within the allowed three
          'reject' replayed, and the replay itself refuses it (guard fails or a forbidden axiom): replay_rejects()
          'none'   no replay at all (refused import, kernel refusal of a forged constant, tampered olean, timeout)
  expect  what hf_witness.judge() decides (positive or not); reductions and values replay 'ok' but stay native-only.
Cases:
  - merged proofs from main (must be positive);
  - every check.sh guard form on a small trusted statement module (OMAFix.Stmt, Init only, built first like an H3
    prebuilt statement): proof, disproof, value, reduction with and without hypotheses, step target (reduction
    proving a merged H), step (proof of a merged H), universe-polymorphic statement; each with a wrong variant;
  - bad imports (`import Lean`, another merged module than lint's);
  - known-bad oleans that compile (`sorry`, wrong statement), marked `control`: what the witness requires of the
    job's negative control, so a replay that always prints guard "ok" fails here;
  - extra axiom, native_decide, shadowed statement, forged constant (kernel check skipped), tampered olean;
  - a submission that redeclares the target (review B): compiled against a decoy OMAFix.Stmt (`decoy`), its olean
    imports the real one and declares `Fix.p : True` itself, unsafe or partial (constants Environment.replay skips)
    or as a duplicate theorem; the replay must refuse each (no replay), while a well-founded definition (whose
    `_unsafe_rec` companion is partial) still replays ok.
Usage, from a directory holding hf_replay.lean, hf_witness.py and this file:
    python3 -I -u replay_selftest.py <main commit>          the HF Job (cache from /store, Mathlib cases included)
    python3 -I -u replay_selftest.py --local <workdir>      Init-only cases with `lean` from PATH (v4.33.1)
"""
import gzip, hashlib, json, os, runpy, shutil, subprocess as sp, sys, time, concurrent.futures as cf
from pathlib import Path

R = Path(__file__).resolve().parent
PREFIX, INDEX = 'lean-fc433-v1-20261216-1656', '96f5a49c583acc4fa6386c2f0f2bee27bc44527bf8f24ee070bda0df416e0e97'
PROBE = 'import Lean\nopen Lean\n#check @readModuleData\n#check @importModules\n#check @Environment.replay\n#check @Kernel.Environment.addDecl\n#check @Core.CoreM.toIO\n#check @Syntax.decodeNameLit\n#check @ModuleData.constNames\n#check @Environment.toKernelEnv\n#check @List.idxOf\n#check @Environment.freeRegions\n#check @Kernel.Environment.find?\n#check @Environment.contains\n#print Core.Context\n'
# Trusted modules the fixtures import, built before any case (as H3 prebuilds merged statements from main).
FIX_MODULES = {
 "OMAFix.Stmt": "theorem Fix.p : ∀ n : Nat, n + 0 = n := sorry\ntheorem Fix.d : ∀ n : Nat, n + 1 = n := sorry\ndef Fix.ans : Nat := sorry\ntheorem Fix.v : Fix.ans + Fix.ans = 4 := sorry\ntheorem Fix.u.{u} : ∀ (α : Sort u) (a : α), a = a := sorry\ndef OMA.R_z.H1 : Prop := ∀ n : Nat, 0 + n = n\n",
 "OMAFix.Other": "def OMAFix.other : Nat := 1\n",
}
FIX = "import OMAFix.Stmt\n"
# Decoy versions of OMAFix.Stmt an attacker compiles against (the olean's header still says `import OMAFix.Stmt`, so
# the replay imports the real one, whose Fix.p the submission then redeclares).
DECOYS = {"empty": "", "meta": "import Lean\n"}
NEG501 = "import FormalConjectures.ErdosProblems.«501»\n"
SYN = {
 "syn_ok": "theorem OMA.solution : type_of% @Nat.add_comm := fun n m => Nat.add_comm n m\n",
 "syn_sorry": "theorem OMA.solution : type_of% @Nat.add_comm := by sorry\n",
 "syn_axiom": "axiom OMA.cheat : ∀ n m : Nat, n + m = m + n\ntheorem OMA.solution : type_of% @Nat.add_comm := OMA.cheat\n",
 "syn_native": "theorem OMA.solution : type_of% @Nat.zero_lt_one := by native_decide\n",
 "syn_stmt": "theorem OMA.solution : ∀ n : Nat, n + 0 = n := fun n => rfl\n",
 "syn_forged": "import Lean\nopen Lean Elab Command\n-- an olean whose proof the kernel never checked: the elaborator's kernel check is skipped\nrun_cmd liftCoreM do\n  let ty := (← getConstInfo ``Nat.add_comm).type\n  withOptions (fun o => o.setBool `debug.skipKernelTC true) do\n    addDecl <| .thmDecl { name := `OMA.solution, levelParams := [], type := ty, value := mkConst ``True.intro }\n",
 "syn_shadow": "theorem OMA.fake : True := trivial\ntheorem OMA.solution : type_of% @OMA.fake := trivial\n",
 "syn_import": "import Lean\ntheorem OMA.solution : type_of% @Nat.add_comm := fun n m => Nat.add_comm n m\n",
 "syn_wf": "def OMA.f (n : Nat) : Nat := if h : n = 0 then 0 else OMA.f (n / 2)\ntermination_by n\ndecreasing_by omega\n"
           "theorem OMA.solution : type_of% @Nat.add_comm := fun n m => (fun _ => Nat.add_comm n m) (OMA.f n)\n",
 # review B: the submission redeclares the target Fix.p with type True (built against a decoy OMAFix.Stmt)
 "atk_unsafe_target": FIX + "unsafe def Fix.p : True := trivial\ntheorem OMA.solution : True := trivial\n",
 "atk_partial_target": FIX + "open Lean Elab Command\nrun_cmd liftCoreM do\n  addDecl <| .defnDecl { name := `Fix.p, "
                       "levelParams := [], type := mkConst ``True, value := mkConst ``True.intro, hints := .opaque, "
                       "safety := .partial }\ntheorem OMA.solution : True := trivial\n",
 "atk_dup_theorem": FIX + "theorem Fix.p : ∀ n : Nat, n + 0 = n := fun n => rfl\n"
                    "theorem OMA.solution : type_of% @Fix.p := Fix.p\n",
 # constants the replay would skip, under names of their own: refused too (only a safe definition's _unsafe_rec passes)
 "atk_unsafe_aux": FIX + "unsafe def OMA.aux : Nat := 0\ntheorem OMA.solution : type_of% @Fix.p := fun n => rfl\n",
 "atk_partial_aux": FIX + "open Lean Elab Command\nrun_cmd liftCoreM do\n  addDecl <| .defnDecl { name := `OMA.aux, "
                     "levelParams := [], type := mkConst ``Nat, value := mkConst ``Nat.zero, hints := .opaque, "
                     "safety := .partial }\ntheorem OMA.solution : ∀ n : Nat, n + 0 = n := fun n => rfl\n",
 # check.sh guard forms (tests/test_check.py test_statement_guard), each with a wrong variant
 "fix_proof": FIX + "theorem OMA.solution : type_of% @Fix.p := fun n => rfl\n",
 "fix_disproof": FIX + "theorem OMA.disproof : ¬ (type_of% @Fix.d) := fun h => Nat.succ_ne_self 0 (h 0)\n",
 "fix_disproof_wrong": FIX + "theorem OMA.disproof : type_of% @Fix.p := fun n => rfl\n",
 "fix_value": FIX + "def OMA.answer : Nat := 2\ntheorem OMA.solution : Fix.ans = OMA.answer → type_of% @Fix.v :=\n  fun h => Eq.subst (motive := fun x => x + x = 4) h.symm (rfl : OMA.answer + OMA.answer = 4)\n",
 "fix_value_wrong": FIX + "def OMA.answer : Nat := 2\ntheorem OMA.solution : type_of% @Fix.p := fun n => rfl\n",
 "fix_reduction": FIX + "def OMA.R_x.H1 : Prop := ∀ n : Nat, n + 0 = n\ndef OMA.R_x.H2 : Prop := True\ntheorem OMA.R_x.main : OMA.R_x.H1 → OMA.R_x.H2 → type_of% @Fix.p := fun h _ => h\n",
 "fix_reduction_swapped": FIX + "def OMA.R_x.H1 : Prop := ∀ n : Nat, n + 0 = n\ndef OMA.R_x.H2 : Prop := True\ntheorem OMA.R_x.main : OMA.R_x.H2 → OMA.R_x.H1 → type_of% @Fix.p := fun _ h => h\n",
 "fix_reduction_nohyp": FIX + "theorem OMA.R_y.main : type_of% @Fix.p := fun n => rfl\n",
 "fix_step_target": FIX + "theorem OMA.R_s.main : OMA.R_z.H1 := fun n => Nat.zero_add n\n",
 "fix_step_target_wrong": FIX + "theorem OMA.R_s.main : ∀ n : Nat, n + 0 = n := fun n => rfl\n",
 "fix_step": FIX + "theorem OMA.solution : OMA.R_z.H1 := fun n => Nat.zero_add n\n",
 "fix_step_wrong": FIX + "theorem OMA.solution : ∀ n : Nat, n + 0 = n := fun n => rfl\n",
 "fix_universe": FIX + "theorem OMA.solution : type_of% @Fix.u := fun _ _ => rfl\n",
 "fix_universe_mono": FIX + "theorem OMA.solution : ∀ (α : Type) (a : α), a = a := fun _ _ => rfl\n",
 "fix_import_other": FIX + "import OMAFix.Other\ntheorem OMA.solution : type_of% @Fix.p := fun n => rfl\n",
 # known-bad oleans that compile: the negative control's job
 "neg_fix_sorry": FIX + "theorem OMA.solution : type_of% @Fix.p := by sorry\n",
 "neg_fix_stmt": FIX + "theorem OMA.solution : ∀ n : Nat, 0 + n = n := Nat.zero_add\n",
 "neg_erdos501_sorry": NEG501 + "theorem OMA.solution : type_of% @Erdos501.erdos_501.variants.gladysz_size2 := by sorry\n",
 "neg_erdos501_stmt": NEG501 + "theorem OMA.solution : True := trivial\n",
}
E501 = "FormalConjectures.ErdosProblems.«501»"
P, D = "type_of% @Fix.p", "type_of% @Fix.d"
CASES = [
 dict(name="pos_erdos501", build=E501, target="type_of% @Erdos501.erdos_501.variants.gladysz_size2", replay="ok",
      expect=True, path="proofs/Erdos501.erdos_501.variants.gladysz_size2.lean",
      blob="3e62f66d34f30cf2f03f0eada4c990463611dff0"),
 dict(name="real_erdos1048", build="FormalConjectures.ErdosProblems.«1048»",
      target="type_of% @Erdos1048.erdos_1048.variants.r_le_one", replay="ok", expect=True,
      path="proofs/Erdos1048.erdos_1048.variants.r_le_one.lean", blob="9ce50cdc4a5b4f894c5664c6a29227c89bc36862"),
 dict(name="syn_ok", target="type_of% @Nat.add_comm", replay="ok", expect=True),
 dict(name="syn_sorry", target="type_of% @Nat.add_comm", replay="reject", expect=False, control=True),
 dict(name="syn_axiom", target="type_of% @Nat.add_comm", replay="reject", expect=False),
 dict(name="syn_native", target="type_of% @Nat.zero_lt_one", replay="reject", expect=False),
 dict(name="syn_stmt", target="type_of% @Nat.add_comm", replay="reject", expect=False, control=True),
 dict(name="syn_forged", target="type_of% @Nat.add_comm", imports="Lean", replay="none", expect=False),
 dict(name="syn_import", target="type_of% @Nat.add_comm", replay="none", expect=False, guard="bad import"),
 dict(name="syn_shadow", target="type_of% @OMA.fake", replay="reject", expect=False),
 dict(name="tampered_syn_ok", src="syn_ok", tamper=True, target="type_of% @Nat.add_comm", replay="none", expect=False),
 dict(name="syn_wf", target="type_of% @Nat.add_comm", replay="ok", expect=True),
 # review B: each redeclares the target; with the lookup of r3 (submission first) the first two replayed guard "ok"
 dict(name="atk_unsafe_target", decoy="empty", target=P, replay="none", expect=False),
 dict(name="atk_partial_target", decoy="meta", target=P, replay="none", expect=False),
 dict(name="atk_dup_theorem", decoy="empty", target=P, replay="none", expect=False),
 dict(name="atk_unsafe_aux", target=P, replay="none", expect=False),
 dict(name="atk_partial_aux", decoy="meta", target=P, replay="none", expect=False),
 # guard forms; a reduction or a value replays ok but is never positive (the olean is not bound to the source)
 dict(name="fix_proof", guard="proof", target=P, replay="ok", expect=True),
 dict(name="fix_disproof", guard="disproof", target=D, theorem="OMA.disproof", replay="ok", expect=True),
 dict(name="fix_disproof_wrong", guard="disproof", target=P, theorem="OMA.disproof", replay="reject", expect=False),
 dict(name="fix_value", guard="value", target="type_of% @Fix.v", skipAxiomsOf=["Fix.ans"], replay="ok", expect=False),
 dict(name="fix_value_wrong", guard="value", target="type_of% @Fix.v", skipAxiomsOf=["Fix.ans"], replay="reject",
      expect=False),
 dict(name="fix_reduction", guard="reduction", type="reduction", target=P, theorem="OMA.R_x.main",
      hypotheses=["a", "b"], replay="ok", expect=False),
 dict(name="fix_reduction_swapped", guard="reduction", type="reduction", target=P, theorem="OMA.R_x.main",
      hypotheses=["a", "b"], replay="reject", expect=False),
 dict(name="fix_reduction_nohyp", guard="reduction", type="reduction", target=P, theorem="OMA.R_y.main",
      replay="ok", expect=False),
 dict(name="fix_step_target", guard="step target", type="reduction", target="OMA.R_z.H1", theorem="OMA.R_s.main",
      replay="ok", expect=False),
 dict(name="fix_step_target_wrong", guard="step target", type="reduction", target="OMA.R_z.H1",
      theorem="OMA.R_s.main", replay="reject", expect=False),
 dict(name="fix_step", guard="step", type="step", target="OMA.R_z.H1", replay="ok", expect=True),
 dict(name="fix_step_wrong", guard="step", type="step", target="OMA.R_z.H1", replay="reject", expect=False),
 dict(name="fix_universe", guard="universe-polymorphic", target="type_of% @Fix.u", replay="ok", expect=True),
 dict(name="fix_universe_mono", guard="universe-polymorphic", target="type_of% @Fix.u", replay="reject",
      expect=False),
 dict(name="fix_import_other", guard="bad import", target=P, replay="none", expect=False),
 # known-bad oleans that compile (the negative control must be one of these kinds)
 dict(name="neg_fix_sorry", control=True, target=P, replay="reject", expect=False),
 dict(name="neg_fix_stmt", control=True, guard="proof", target=P, replay="reject", expect=False),
 dict(name="neg_erdos501_sorry", control=True, build=E501, target="type_of% @Erdos501.erdos_501.variants.gladysz_size2",
      replay="reject", expect=False),
 dict(name="neg_erdos501_stmt", control=True, build=E501, target="type_of% @Erdos501.erdos_501.variants.gladysz_size2",
      replay="reject", expect=False),
]
GUARD_FORMS = {'proof', 'disproof', 'value', 'reduction', 'step target', 'step', 'universe-polymorphic', 'bad import'}

Wt = runpy.run_path(str(R / 'hf_witness.py'))


def lint_of(c):
    kind = c.get('type', 'proof')
    imports = c.get('imports') or c.get('build') or ('OMAFix.Stmt' if c['name'].startswith(('fix_', 'neg_fix', 'atk_')) else 'Init')
    lint = dict(ok=True, errors=[], type=kind, file='%s/%s.lean' % ('reductions' if kind == 'reduction' else 'proofs',
                                                                    c['name']),
                imports=imports, target=c['target'], theorem=c.get('theorem', 'OMA.solution'))
    for k in ('hypotheses', 'skipAxiomsOf'):
        if k in c:
            lint[k] = c[k]
    return lint


def outcome(replay):
    if replay is None:
        return 'none'
    if Wt['replay_rejects'](replay):
        return 'reject'
    ok = (type(replay) is dict and replay.get('replayed') is True and replay.get('guard') == 'ok'
          and type(replay.get('axioms')) is list and not set(replay['axioms']) - Wt['ALLOWED_AXIOMS'])
    return 'ok' if ok else 'other'


def evaluate(c, lint, replay, olean_sha):
    verdict = dict(lint, verdict='accepted', reason='kernel accepted; (simulated: worst case, check.sh fooled)', log='')
    pos, why = Wt['judge'](lint['file'], lint, verdict, replay, olean_sha)
    got = outcome(replay)
    return dict(case=c['name'], guard=c.get('guard'), control=c.get('control', False), expect=c['expect'],
                positive=pos, why=why, replay_expect=c['replay'], replay_got=got,
                ok=pos == c['expect'] and got == c['replay'], replay=replay)


def tamper(olean):
    b = bytearray(olean.read_bytes()); n = len(b)
    for start in (n // 3, n // 2, 2 * n // 3):
        for i in range(start, min(n, start + 256)):
            b[i] ^= 0x5a
    olean.write_bytes(bytes(b))


def decoy(lean_cmd, c, d, env):
    """Build the decoy OMAFix.Stmt of case `c` into the new directory `d` (sources in d/src); returns its lib dir."""
    src, lib = d / 'src', d / 'lib'
    f, o = src / 'OMAFix' / 'Stmt.lean', lib / 'OMAFix' / 'Stmt.olean'
    for x in (f, o):
        x.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(DECOYS[c['decoy']])
    r = sp.run(lean_cmd + ['-o', str(o), str(f)], env=dict(env, LEAN_PATH=''), cwd=src, capture_output=True,
               timeout=600)
    assert o.exists(), r.stderr.decode()[-800:]
    return str(lib)


def local(work):
    """Init-only cases with `lean` from PATH (it takes the cwd as the module root); the fixture modules go to
    <work>/lib, the search path."""
    work = Path(work).resolve(); lib = work / 'lib'; src = work / 'src'
    for d in (lib, src):
        d.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(lib))
    lean_bin = shutil.which('lean')
    sysroot = sp.run([lean_bin, '--print-prefix'], capture_output=True, text=True).stdout.strip()
    lean_bin = os.path.join(sysroot, 'bin', 'lean')
    for mod, text in FIX_MODULES.items():
        f = src / (mod.replace('.', '/') + '.lean'); f.parent.mkdir(parents=True, exist_ok=True); f.write_text(text)
        o = lib / (mod.replace('.', '/') + '.olean'); o.parent.mkdir(parents=True, exist_ok=True)
        r = sp.run(['lean', '-o', str(o), str(f)], env=env, cwd=src, capture_output=True, timeout=600)
        assert o.exists(), r.stderr.decode()[-800:]

    def one(c):
        name = c['name']
        if c.get('build'):
            return dict(case=name, skipped='needs the Mathlib cache (HF Job)', ok=True)
        lean, olean = work / (name + '.lean'), work / (name + '.olean')
        lean.write_text(SYN[c.get('src') or name])
        cenv = env
        if c.get('decoy') is not None:
            cenv = dict(env, LEAN_PATH=decoy(['lean'], c, work / ('decoy-' + name), env))
        sp.run(['lean', '-o', str(olean), str(lean)], env=cenv, cwd=work, capture_output=True, timeout=900)
        if not olean.exists():
            return dict(case=name, ok=False, why='did not compile: a fixture must compile to an olean')
        if c.get('tamper'):
            tamper(olean)
        lint = lint_of(c)
        spec, thm, skip = Wt['guard_spec'](lint)
        cwd = work / ('cwd-' + name)
        cwd.mkdir(exist_ok=True)
        try:
            r = sp.run(Wt['replay_command'](lean_bin, str(R / 'hf_replay.lean'), str(olean), lint['imports'], spec, thm,
                                            skip),
                       env=Wt['replay_env'](sysroot, [str(lib)], str(work)), cwd=cwd, capture_output=True, timeout=120)
            rc, out = r.returncode, r.stdout.decode()
        except sp.TimeoutExpired:
            rc, out = 124, ''
        replay = json.loads(out.strip().splitlines()[-1]) if rc == 0 and out.strip() else None
        res = evaluate(c, lint, replay, hashlib.sha256(olean.read_bytes()).hexdigest())
        res.pop('replay')
        return res
    with cf.ThreadPoolExecutor(6) as ex:
        results = list(ex.map(one, CASES))
    for r in results:
        print(json.dumps(r, ensure_ascii=False))
    print('SIG summary', json.dumps(dict(all_ok=all(r['ok'] for r in results), cases=len(results))))
    return 0 if all(r['ok'] for r in results) else 1


def say(k, **kw):
    print('SIG', k, json.dumps(kw, ensure_ascii=False), flush=True)


def restore(W):
    d = Path('/store') / PREFIX
    raw = (d / 'index.json').read_bytes()
    assert hashlib.sha256(raw).hexdigest() == INDEX, 'index sha'
    rows = json.loads(raw)
    def unpack(row):
        n, size, zsize, h = row
        b = (d / ('%04d.gz' % n)).read_bytes()
        assert len(b) == zsize and hashlib.sha256(b).hexdigest() == h, 'chunk %d' % n
        a = gzip.decompress(b); assert len(a) == size
        return a
    with cf.ThreadPoolExecutor(4) as pool, sp.Popen(['tar', '-C', str(W), '--no-same-owner', '-xf', '-'], stdin=sp.PIPE) as tar:
        futs = {i: pool.submit(unpack, rows[i]) for i in range(min(6, len(rows)))}
        for i in range(len(rows)):
            tar.stdin.write(futs.pop(i).result())
            if i + 6 < len(rows):
                futs[i + 6] = pool.submit(unpack, rows[i + 6])
        tar.stdin.close()
        assert tar.wait() == 0


def hf(MAIN):
    assert len(MAIN) == 40
    W = Path('/w'); T = W / 't'
    t0 = time.time()
    W.mkdir(exist_ok=True); T.mkdir(exist_ok=True); (W / 'home').mkdir(exist_ok=True)
    restore(W)
    FC = W / 'fc'
    ENV = {'PATH': '%s/elan/bin:/usr/local/bin:/usr/bin:/bin' % W, 'HOME': str(W / 'home'), 'ELAN_HOME': str(W / 'elan'),
           'LANG': 'C.UTF-8', 'TMPDIR': str(W / 'home')}
    def run(cmd, timeout=1800):
        t = time.time()
        try:
            r = sp.run(cmd, cwd=FC, env=ENV, capture_output=True, timeout=timeout)
        except sp.TimeoutExpired as e:  # as the witness: no answer in time is no replay
            return 124, (e.stdout or b'').decode('utf-8', 'replace'), 'timeout', round(time.time() - t, 1)
        return r.returncode, r.stdout.decode('utf-8', 'replace'), r.stderr.decode('utf-8', 'replace'), round(time.time() - t, 1)
    say('cache', seconds=round(time.time() - t0, 1), toolchain=(FC / 'lean-toolchain').read_text().strip(),
        lean=run(['lean', '--version'])[1].strip())
    (T / 'Probe.lean').write_text(PROBE)
    rc, out, err, s = run(['lake', 'env', 'lean', str(T / 'Probe.lean')])
    say('probe', rc=rc, out=out[-6000:], err=err[-1000:])
    shutil.copy(R / 'hf_replay.lean', T / 'hf_replay.lean')
    rc, out, err, s = run(['lake', 'env', 'lean', str(T / 'hf_replay.lean')])
    say('compile', rc=rc, seconds=s, out=out[-8000:], err=err[-2000:])
    # the fixtures' trusted modules, into the project's own lib dir (on `lake env`'s search path), sources in the root
    lib = FC / '.lake' / 'build' / 'lib' / 'lean'
    for mod, text in FIX_MODULES.items():
        f = FC / (mod.replace('.', '/') + '.lean'); f.parent.mkdir(parents=True, exist_ok=True); f.write_text(text)
        o = lib / (mod.replace('.', '/') + '.olean'); o.parent.mkdir(parents=True, exist_ok=True)
        rc, out, err, s = run(['lake', 'env', 'lean', '-o', str(o), str(f)])
        say('fixture', module=mod, rc=rc, built=o.exists(), msgs=(out + err)[-600:])
    # the replay's environment, as the witness builds it: the toolchain's lean, the package lib dirs as LEAN_PATH
    lean_bin = os.path.realpath(run(['elan', 'which', 'lean'])[1].strip())
    toolchain = os.path.dirname(os.path.dirname(lean_bin))
    tlib = os.path.join(toolchain, 'lib', 'lean')
    roots = [p for p in run(['lake', 'env', 'printenv', 'LEAN_PATH'])[1].strip().split(os.pathsep)
             if p and os.path.realpath(p) != os.path.realpath(tlib)]
    checks = {}
    for d in roots + [toolchain]:
        t = time.time()
        try:
            Wt['trusted_dir'](d)
            checks[d] = 'ok %.1fs' % (time.time() - t)
        except Exception as e:  # informative: H6 says what the harness must make true
            checks[d] = 'refused: %s' % str(e)[:200]
    say('replay_env', lean=lean_bin, toolchain=toolchain, search_path=roots, trusted_dir=checks)
    built = set()
    results = []
    CT = FC / 'OMASelftest'  # `lean -o` only takes a file inside the project root
    CT.mkdir(exist_ok=True)
    for c in CASES:
        name = c['name']
        lean = CT / (name + '.lean'); olean = CT / (name + '.olean')
        base = c.get('src') or name
        if base in SYN:
            lean.write_text(SYN[base])
        else:
            # raw.githubusercontent.com rate-limits HF Jobs egress (429); jsDelivr serves the same pinned file
            for url in ('https://raw.githubusercontent.com/lefttosolve2/open-math-agents/%s/%s',
                        'https://cdn.jsdelivr.net/gh/lefttosolve2/open-math-agents@%s/%s'):
                if sp.run(['curl', '-fsSL', '--retry', '3', '-o', str(lean), url % (MAIN, c['path'])]).returncode == 0:
                    break
            else:
                raise SystemExit('cannot fetch ' + c['path'])
            assert hashlib.sha1(b'blob %d\0' % lean.stat().st_size + lean.read_bytes()).hexdigest() == c['blob'], c['path']
        if c.get('build') and c['build'] not in built:
            rc, out, err, s = run(['lake', 'build', c['build']], timeout=3000)
            say('build', module=c['build'], rc=rc, seconds=s, tail=(out + err)[-800:])
            built.add(c['build'])
        if c.get('decoy') is not None:  # the attacker's build: the toolchain's lean, the decoy as the only module
            dl = decoy([lean_bin], c, T / ('decoy-' + name), ENV)
            t = time.time()
            r = sp.run([lean_bin, '-o', str(olean), str(lean)], cwd=CT, env=dict(ENV, LEAN_PATH=dl),
                       capture_output=True, timeout=900)
            rc, out, err, s = (r.returncode, r.stdout.decode('utf-8', 'replace'), r.stderr.decode('utf-8', 'replace'),
                               round(time.time() - t, 1))
        else:
            rc, out, err, s = run(['lake', 'env', 'lean', '-o', str(olean), str(lean)])
        say('elab', case=name, rc=rc, seconds=s, msgs=(out + err)[-1500:])
        if not olean.exists():
            results.append(dict(case=name, ok=False, why='did not compile: a fixture must compile to an olean'))
            continue
        if c.get('tamper'):  # flip bytes in the middle of the constants area
            tamper(olean)
        lint = lint_of(c)
        spec, thm, skip = Wt['guard_spec'](lint)
        cwd = T / ('cwd-' + name)  # fresh and empty: nothing for lean to pick up from the working directory
        cwd.mkdir()
        argv = Wt['replay_command'](lean_bin, str(T / 'hf_replay.lean'), str(olean), lint['imports'], spec, thm, skip)
        t = time.time()
        try:
            r = sp.run(argv, cwd=cwd, env=Wt['replay_env'](toolchain, roots, str(W / 'home')), capture_output=True,
                       timeout=120 if c.get('tamper') else 900)
            rc, out, err = r.returncode, r.stdout.decode('utf-8', 'replace'), r.stderr.decode('utf-8', 'replace')
        except sp.TimeoutExpired:  # as the witness: no answer in time is no replay
            rc, out, err = 124, '', 'timeout'
        s = round(time.time() - t, 1)
        replay = None
        if rc == 0 and out.strip():
            try:
                replay = json.loads(out.strip().splitlines()[-1])
            except ValueError:
                pass
        say('replay', case=name, rc=rc, seconds=s, out=out[-600:], err=err[-600:])
        res = evaluate(c, lint, replay, hashlib.sha256(olean.read_bytes()).hexdigest())
        if replay:
            res['replay'] = {k: replay.get(k) for k in ('guard', 'axioms', 'imports', 'constants')}
            # the witness refuses a replay that read modules outside the checked search path and the toolchain
            sp_ok = all(any(os.path.realpath(p) == os.path.realpath(r) or os.path.realpath(p).startswith(
                os.path.realpath(r) + os.sep) for r in roots + [tlib]) for p in replay.get('search_path', []))
            res['search_path_ok'] = sp_ok
            res['ok'] = res['ok'] and sp_ok
        results.append(res)
    say('summary', all_ok=all(r.get('ok') for r in results), results=results, seconds=round(time.time() - t0, 1))


if __name__ == '__main__':
    if sys.argv[1:2] == ['--local']:
        sys.exit(local(sys.argv[2]))
    hf(sys.argv[1])
