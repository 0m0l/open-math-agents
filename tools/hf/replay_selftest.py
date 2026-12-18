#!/usr/bin/env python3
"""tools/hf/replay_selftest.py: DESIGN.md D6. One HF Job (cpu-upgrade, bucket Left-To-Solve/lean-audit-staging at /store,
read-only; no token, no key, no secret) that compiles hf_replay.lean on the pinned toolchain and replays known cases:
merged proofs (must be positive), and sorry / extra axiom / native_decide / changed statement / statement declared by
the file / import outside lint's / tampered olean (must not). check.sh is simulated as fooled (always "accepted"), so
every rejection here comes from the witness's own replay. Each rejected case also reports `replay_rejects`: whether the
replay ran and itself refused it (what the witness now requires of the negative control). Usage, from a directory holding hf_replay.lean, hf_witness.py and this file:
    python3 -I -u replay_selftest.py <main commit>
"""
import gzip, hashlib, json, os, runpy, shutil, subprocess as sp, sys, time, concurrent.futures as cf
from pathlib import Path

R = Path(__file__).resolve().parent
MAIN = sys.argv[1]
assert len(MAIN) == 40
W = Path('/w'); T = W / 't'
PREFIX, INDEX = 'lean-fc433-v1-20261216-1656', '96f5a49c583acc4fa6386c2f0f2bee27bc44527bf8f24ee070bda0df416e0e97'
PROBE = 'import Lean\nopen Lean\n#check @readModuleData\n#check @importModules\n#check @Environment.replay\n#check @Kernel.Environment.addDecl\n#check @Core.CoreM.toIO\n#check @Syntax.decodeNameLit\n#check @ModuleData.constNames\n#check @Environment.toKernelEnv\n#check @List.idxOf\n#check @Environment.freeRegions\n#check @Kernel.Environment.find?\n#check @Environment.contains\n#print Core.Context\n'
SYN = {
 "syn_ok": "theorem OMA.solution : type_of% @Nat.add_comm := fun n m => Nat.add_comm n m\n",
 "syn_sorry": "theorem OMA.solution : type_of% @Nat.add_comm := by sorry\n",
 "syn_axiom": "axiom OMA.cheat : ∀ n m : Nat, n + m = m + n\ntheorem OMA.solution : type_of% @Nat.add_comm := OMA.cheat\n",
 "syn_native": "theorem OMA.solution : type_of% @Nat.zero_lt_one := by native_decide\n",
 "syn_stmt": "theorem OMA.solution : ∀ n : Nat, n + 0 = n := fun n => rfl\n",
 "syn_forged": "import Lean\nopen Lean Elab Command\n-- an olean whose proof the kernel never checked: the elaborator's kernel check is skipped\nrun_cmd liftCoreM do\n  let ty := (← getConstInfo ``Nat.add_comm).type\n  withOptions (fun o => o.setBool `debug.skipKernelTC true) do\n    addDecl <| .thmDecl { name := `OMA.solution, levelParams := [], type := ty, value := mkConst ``True.intro }\n",
 "syn_shadow": "theorem OMA.fake : True := trivial\ntheorem OMA.solution : type_of% @OMA.fake := trivial\n",
 "syn_import": "import Lean\ntheorem OMA.solution : type_of% @Nat.add_comm := fun n m => Nat.add_comm n m\n"
}
CASES = [
 {
  "name": "pos_erdos501",
  "build": "FormalConjectures.ErdosProblems.«501»",
  "target": "type_of% @Erdos501.erdos_501.variants.gladysz_size2",
  "expect": True,
  "path": "proofs/Erdos501.erdos_501.variants.gladysz_size2.lean",
  "blob": "3e62f66d34f30cf2f03f0eada4c990463611dff0"
 },
 {
  "name": "real_erdos1048",
  "build": "FormalConjectures.ErdosProblems.«1048»",
  "target": "type_of% @Erdos1048.erdos_1048.variants.r_le_one",
  "expect": True,
  "path": "proofs/Erdos1048.erdos_1048.variants.r_le_one.lean",
  "blob": "9ce50cdc4a5b4f894c5664c6a29227c89bc36862"
 },
 {
  "name": "syn_ok",
  "target": "type_of% @Nat.add_comm",
  "expect": True
 },
 {
  "name": "syn_sorry",
  "target": "type_of% @Nat.add_comm",
  "expect": False
 },
 {
  "name": "syn_axiom",
  "target": "type_of% @Nat.add_comm",
  "expect": False
 },
 {
  "name": "syn_native",
  "target": "type_of% @Nat.zero_lt_one",
  "expect": False
 },
 {
  "name": "syn_stmt",
  "target": "type_of% @Nat.add_comm",
  "expect": False
 },
 {
  "name": "syn_forged",
  "target": "type_of% @Nat.add_comm",
  "imports": "Lean",
  "expect": False
 },
 {
  "name": "syn_import",
  "target": "type_of% @Nat.add_comm",
  "expect": False
 },
 {
  "name": "syn_shadow",
  "target": "type_of% @OMA.fake",
  "expect": False
 },
 {
  "name": "tampered_syn_ok",
  "from": "syn_ok",
  "target": "type_of% @Nat.add_comm",
  "expect": False
 }
]
t0 = time.time()

def say(k, **kw):
    print('SIG', k, json.dumps(kw, ensure_ascii=False), flush=True)

def restore():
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

W.mkdir(exist_ok=True); T.mkdir(exist_ok=True); (W / 'home').mkdir(exist_ok=True)
restore()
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

Wt = runpy.run_path(str(R / 'hf_witness.py'))
cases = CASES
built = set()
results = []
for c in cases:
    name = c['name']
    # `lean -o` only takes a file inside the project root
    CT = FC / 'OMASelftest'
    CT.mkdir(exist_ok=True)
    lean = CT / (name + '.lean'); olean = CT / (name + '.olean')
    base = c.get('from') or name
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
    rc, out, err, s = run(['lake', 'env', 'lean', '-o', str(olean), str(lean)])
    say('elab', case=name, rc=rc, seconds=s, msgs=(out + err)[-1500:])
    if not olean.exists():
        results.append(dict(case=name, expect=c['expect'], positive=False, why='no olean'))
        continue
    if c.get('from'):  # flip bytes in the middle of the constants area
        b = bytearray(olean.read_bytes()); n = len(b)
        for start in (n // 3, n // 2, 2 * n // 3):
            for i in range(start, min(n, start + 256)):
                b[i] ^= 0x5a
        olean.write_bytes(bytes(b))
    lint = dict(ok=True, errors=[], type='proof', file='proofs/%s.lean' % name,
                imports=c.get('imports') or c.get('build') or 'Init', target=c['target'], theorem='OMA.solution')
    spec, thm, skip = Wt['guard_spec'](lint)
    rc, out, err, s = run(['lake', 'env', 'lean', '--run', str(T / 'hf_replay.lean'), str(olean), lint['imports'], *spec,
                           '--', thm, *skip], timeout=120 if c.get('from') else 900)
    replay = None
    if rc == 0 and out.strip():
        try:
            replay = json.loads(out.strip().splitlines()[-1])
        except ValueError:
            pass
    verdict = dict(lint, verdict='accepted', reason='kernel accepted; (simulated: worst case, check.sh fooled)', log='')
    sha = hashlib.sha256(olean.read_bytes()).hexdigest()
    pos, why = Wt['judge'](lint['file'], lint, verdict, replay, sha)
    say('replay', case=name, rc=rc, seconds=s, out=out[-1500:], err=err[-1500:])
    results.append(dict(case=name, expect=c['expect'], positive=pos, why=why, replay=replay, ok=pos == c['expect'],
                        replay_rejects=Wt['replay_rejects'](replay)))
say('summary', all_ok=all(r.get('ok') for r in results), results=results, seconds=round(time.time() - t0, 1))
