# HF Jobs signer: what a listed key attests, and who holds it

Status: **off**. `tools/hf_trusted_keys.json` is empty, so `tools/hf_gate.py` accepts nothing, whatever is signed.
This branch adds code for review only. Nothing on GitHub or HF runs it yet. No key exists, and no real key is in
the repository.

Files:
- `tools/hf/hf_witness.py`: the witness process. It holds the witness key and decides each row.
- `tools/hf/hf_replay.lean`: the witness's own kernel replay, guard and axiom check of each `.olean`.
  Compiled and run on Lean v4.33.1 by `tools/hf/replay_selftest.py` (HF Job 6b24d6f80b2303e81590ca7d, see D6).
- `tools/hf/replay_selftest.py`: the D6 self-test (no key, no secret; test cases only): the HF Job, or
  `--local DIR` for its Init-only cases with a local Lean v4.33.1.
- `tools/hf/hf_review.py`: the reviewer (the second key), the pre-signature sample, the stock re-check and
  revocation.
- `tools/hf/campaign.py` and `.github/workflows/hf-campaign.yml`: the trusted (GitHub) side of a campaign: case
  selection, H3 olean pins, runtime pins, the HF job spec, launch, collect and publish (§13). Off by default.
- `tests/test_hf_signer.py`: 30 tests with throwaway keys (class `MustFix`: one test or more per item of §10;
  class `MustFixR3`: one test or more per item of §11; class `ReplaySelftestCases`: the self-test's case list and
  verdict logic). They check that every packet the signer side produces
  passes the unchanged `hf_gate.delivery()`/`evidence()`, and that every faulty path signs nothing.

`hf_gate.py` keeps the format below. Its only change (§11) is that `match()` refuses replacements, value problems
and reductions for an HF accept (`tests/test_hf_gate.py` `test_hf_accepts_only_new_plain_proofs`).

Prerequisite: the single-key path (`reuse_hf_check` → `hf_receipt.py` → `hf_reviewer.pub`) is removed on
`claude/hf-single-key-off`. That must be on main before any key is listed.

## 1. The signed statement

A packet is `{campaign, receipt}`, and the receipt is `witness_body.witness_sig.review_body.review_sig`
(Ed25519 over canonical JSON). Each field the request asked for maps to one place:

| Wanted | Where it is bound | Who produces it |
|---|---|---|
| file path, blob id, sha256 of the proof | `campaign.cases[pr].files[0]`, and `row.item = sha(case)` | campaign author; the witness re-hashes the bytes it is given and stops the job on any difference |
| statement / prerequisite files (path, blob, sha256) | `campaign.cases[pr].files[1:]` | campaign author; `hf_gate.match()` rebuilds them from main |
| head, old version (shorter proof) | `campaign.cases[pr].head/old` | campaign; the gate checks the merge tree and `prooflen.py` |
| check.sh, lint.py, guard, audit, stage, catalogs | `campaign.files` (13 blob ids) | campaign; the gate checks them against main; the record repeats `checker` |
| Lean toolchain, Mathlib rev, cache index, image digest, sandbox, witness and replay code | `campaign.runtime` = `measure(spec)`: sha256 of each file plus fixed values; `report.measurements = [runtime, runtime]`, measured at start and at end | the witness measures it itself, and stops on drift |
| formal-conjectures commit | `campaign.fc` | the gate checks the project HEAD |
| lint result | `row.lint` = sha(canonical lint.json) | the witness hashes; the GitHub worker recomputes lint and compares |
| verdict, guard, axioms, replay | `row.result` = sha(result record); the record (`lts/hf-result/1`) holds verdict, reason, olean sha256, the replay output (guard, axioms, constant count, imports, search path), the guard kind, the prebuilt prerequisites' olean sha256 (`deps`), the statement module and the sha256 of the olean the replay imports for it (`statement`), runtime and checker | witness; the records are published next to the packet; the reviewer checks each one |
| both control files | `context.controls` = {name: [blob id, sha256]}, inside `campaign.context` | campaign author; the witness checks the control bytes |
| positive or not | `row.observed` ∈ positive / review | witness (§3) |
| not_after | `witness.expires = finished + context.expiry` (default 3600 s; the gate takes 900 to 10800), `campaign.closes` (at most 6 h after opens), and the key's own `not_after` in the allow-list | witness, campaign, main |
| job id | `review.job` (the 24-hex HF job id); the reviewer's state binds one job id and one witness part to each campaign (R0) | reviewer, from the HF API |
| job command, image, flavor, secrets | `campaign.request` = sha(normalized job spec) | the reviewer compares it with the HF API record |
| which PRs are accepted | `review.accepted` (positive rows only) | reviewer |

## 2. Process split inside one HF job

```
harness (root, trusted: lts_batch_check.py v4)
 ├─ pops LTS_WITNESS_KEY from its os.environ before anything else, then starts:
 ├─ witness  (root, own pid, PR_SET_DUMPABLE=0, RLIMIT_CORE=0; key read once from its stdin pipe, kept in memory only)
 │    └─ replay per accepted file: python3 -I lts_sandbox.py --uid 45000-49999 ... -- <toolchain>/bin/lean --run
 │       hf_replay.lean <copy> ...  (no lake, read-only olean, no key, no network, an empty cwd; H6)
 └─ per file: lint sandbox, then check sandbox  (lts_sandbox.py, a fresh uid 50000-65000 each; this is the only
      place contributor Lean is elaborated)
```

- The key is never on disk, in an argv or in an environment that any child inherits. The harness already refuses to
  run with a token in its environment. HF injects the secret into pid 1's initial environ only. The v4 hostile
  tests showed that sandbox uids cannot read `/proc/1/environ`, ptrace, `process_vm_readv` or signal root
  processes. The test `test_serve_takes_the_key_on_stdin_only` checks that the witness's argv and environ do not
  contain the key.
- The witness never runs Lean on contributor input itself. It reads the sandbox's files with `O_NOFOLLOW`, only as
  a regular file with one link and a bounded size, and it hashes them itself.
- The witness signs once, at the end of the job, over all rows.

## 3. What the witness re-verifies before a row is positive

A row is `positive` only if all of the following hold. Otherwise it is `review`, and the gate never accepts it.

- **W1.** The bytes the harness staged equal the campaign's blob id and sha256. A mismatch is fatal: nothing is
  signed.
- **W2.** lint.json: `ok`, no errors, `file` equals the path, the type fits the directory, no
  verdict/checker/reason/log keys, and the guard spec can be built (the same name rules as check.sh).
- **W3.** check.sh's verdict.json says `accepted` with "kernel accepted…". Every lint field in it equals lint.json,
  so check.sh used the same lint.
- **W2b.** The kind is one the replay can vouch for: a plain proof or disproof (a `proofs/` file), never a
  replacement (`old` set), a value problem or a reduction. The olean is not bound to the source (§10 item 2), so for
  those kinds a different compiled file could pass the replay and fail stock check.sh; they stay `review` and are
  checked natively.
- **W4.** The witness's own replay (`hf_replay.lean`, in a new sandbox uid) of the `.olean` from the check phase,
  read from a witness-owned read-only copy made once from the descriptor the witness hashed:
  - the olean's imports are only `Init`, lint's `imports` and `Mathlib`/`Mathlib.*` (as lint.py allows in the
    source), with no `import all`; the replay refuses anything else before importing, and the witness checks the
    list it reports;
  - every directory the replay reads modules from (`LEAN_PATH` = the replay config's `search_path`, plus the
    toolchain) is root-owned and writable by no one else, down to every file, checked at the start and at the end
    of the job; the replay reports its search path and the witness refuses any entry outside it;
  - every constant of the submission is re-added by the kernel over trusted imports;
  - `#oma_guard` is rebuilt from constants only (proof, disproof, value or reduction, as in `oma_guard.lean`);
  - the axioms of the theorem are a subset of {propext, Classical.choice, Quot.sound} (value placeholders are
    skipped, as in `oma_audit.lean`);
  - the reported theorem is the lint theorem.
- **W5.** The replay reads the witness's own copy (root-owned, 0444, in a 0711 witness directory), so nothing can
  swap the file between the hash and the replay; the copy's hash is checked again after the replay. lint.json,
  verdict.json and the olean must have one link; the staged body may have more (the harness hardlinks it, as
  `batch_check.sh` does), since its bytes are pinned.
- **W5b.** Prerequisites (`files[1:]`, H3) and the statement:
  - when the witness starts (after the prebuild, before any contributor code), it resolves each merged statement's
    module (`statements/x.lean` -> `OMAStatements.S_x`, as `hf_gate.import_matches()`) in the search path as Lean
    does (first entry that has it, then the toolchain) and hashes that olean;
  - for each case the harness gives the prebuilt source and olean. The source must be the pinned bytes; the olean
    path must be exactly the resolved file, with the hash measured at the start (both fatal otherwise);
  - the module lint imports is resolved the same way and recorded as `statement = [module, sha256]` (for
    `FormalConjectures.*` and `Mathlib` targets too). A row is positive only if that olean exists and, as the gate
    requires, either the module is `Mathlib`/`FormalConjectures.*` with no prerequisite, or it is the one prebuilt
    statement of the case's single `statements/` file (then `deps[0]` and `statement` have the same hash);
  - at the end every statement olean used is resolved and hashed again (fatal if it moved).
- **W5c.** Everything a sandbox wrote (lint.json, verdict.json, the olean, the replay's output) is read without
  following a symlink in any path component (`open_nofollow`: openat from `/`, `O_NOFOLLOW` on each component) and
  decoded strictly (no NaN/Infinity, no duplicate keys, bounded depth). Anything unreadable or malformed makes the
  row `review`; it never stops the job. Only the harness's own inputs (staged body, deps) are fatal.
- **W6.** Job-level checks; any failure is fatal:
  - both controls are the files pinned in `context.controls` and behave: `POSITIVE` must be positive;
    `neg/wrong/POSITIVE` must be rejected by check.sh AND by the witness's own replay of its olean (the replay ran
    and its guard or axioms fail), so each job shows that the replay itself rejects;
  - the runtime is measured twice and equals the campaign;
  - the clock is inside `[opens, closes)`;
  - the campaign names this key as witness and another key as reviewer;
  - the context hash matches.

  A case that was never checked (deadline or fault) is still listed, as `review`.

This removes the single point noted in SANDBOX.md ("in-sandbox code can forge its own verdict.json"). A forged
verdict.json is not enough. To get a positive row, an attacker must also produce an olean that passes an
independent kernel replay, the guard and the axiom audit in another process. That is a kernel-checked proof of the
statement. The only other route is to exploit the olean loader of the replay process (§8).

## 4. Harness changes (tools/hf/lts_batch_check.py; the copy in the HF dataset is still v4)

- **H1.** At startup:

  ```python
  key = os.environ.pop('LTS_WITNESS_KEY')
  witness = WitnessClient([...'serve', ...], key)
  del key
  ```

  Then send both controls before any case.
- **H2.** check.sh writes the olean only if asked. This is a 1-line change and does nothing when the variable is
  unset:

  ```
  MSGS="$(timeout 1800 lake env lean --json ${OPTS[@]+"${OPTS[@]}"} ${OMA_OLEAN_OUT:+-o "$OMA_OLEAN_OUT"} "$SUB" 2>"$ERR")"
  ```

  The harness sets `OMA_OLEAN_OUT=$W/out/sub.olean`.
- **H3.** Merged reductions and statements are built from main in their own sandbox phase, with no contributor
  file present. Their output is read-only to the check phase and is the replay's search path. Today the check
  phase builds them itself, so a compromised phase could swap a statement's olean.
- **H4.** After each case: `observe(pr, {body, lint, verdict, olean, deps})`, `deps` = the prebuilt source and olean
  of each `files[1:]` entry, in order. At the end: `finish`. Then publish the wire
  and the records (`records.jsonl`) to the results dataset. Publish nothing else: no partial wire, and no wire
  after a fault.

- **H5.** The context names both control files' blob id and sha256 (`controls`). The negative control must compile to
  an olean that the replay refuses (for example the positive's statement proved with `sorry`): a file that does not
  compile shows nothing about the replay, and the witness now stops the job on it.
- **H6.** The replay runs without lake. `lake env lean` reads `lakefile.lean` (code), `lake-manifest.json` and `.lake`
  from its working directory, none of which `trusted_dir` covered. The witness now builds the whole command and
  environment itself from `replay.json` = `{"python", "toolchain", "search_path", "timeout"?, "nproc"?}` (any other
  key, such as `argv`, `env`, `cwd` or `sandbox: false`, is refused):

  ```
  <python> -I <lts_sandbox.py> --uid <45000-49999> --nproc N --rw <home> --ro <cwd> --ro <stage> --ro <dir of hf_replay.lean>
      --ro <toolchain> --ro <search_path>... -- <toolchain>/bin/lean --run <hf_replay.lean> <copy> <import> <guard spec> -- <theorem> [skip]
  env = {LEAN_PATH: search_path, LEAN_SYSROOT: toolchain, HOME/TMPDIR: home, PATH: /usr/bin:/bin, LANG: C.UTF-8}
  cwd = a fresh, empty, witness-owned directory
  ```

  What the harness must provide:
  - `runtime.files` measures `python3`, `lts_sandbox.py`, `lean` and `hf_replay.lean` (and the rest, as before);
    `python` is the measured `python3`, and the measured `lean` is `<toolchain>/bin/lean` (the real binary, not the
    elan proxy);
  - `toolchain` (the elan toolchain directory: `bin/lean`, `lib/lean`, `lib/libleanshared.so`) passes
    `trusted_dir`; python, lts_sandbox.py, lean and hf_replay.lean pass `trusted_file` (regular, owned by root,
    no group/other write, nor any ancestor directory). Checked at the start, before every replay and at the end,
    next to the two runtime measurements, so a swap between them (A-B-A) needs root;
  - `search_path`: the root-owned, read-only lib directories that exist, in the order `lake env` gives them for
    the pinned project (leave out entries missing from the cache, such as `Cli`'s): every package's `.lake/build/lib/lean` (Mathlib and its dependencies, formal-conjectures) and the H3
    prebuilt modules' lib directory. The toolchain's `lib/lean` is added by Lean itself (last);
  - the H3 prebuild finishes before the witness starts.

## 5. Reviewer: the second key, held off HF

`hf_review.py review` signs only after all of the following:

- **R0.** One witness part per campaign. The first witness part whose signature verifies for a campaign is bound to it
  in the reviewer's state directory (`--state`: owned by the reviewer, writable by no one else, nor its ancestors),
  as `{campaign, witness: sha(witness part), job, rate, minimum}`, written once (fsync'd temp file, `link(2)`,
  fsync of the directory) before any sampled PR is printed. Another witness part or another job id for the same
  campaign is refused with an alert (exit 4, `hf-witness-reroll`): without it, exit 2 printed the sample, and a job
  holding the witness key could re-sign its body with a new `finished` until no forged row was sampled. The seed
  stays HMAC(reviewer secret, witness part).

- **R1.** The campaign passes `hf_gate.policy()` and names this reviewer key. The witness key and its own key are listed for their roles in
  main's `hf_trusted_keys.json`, and neither is past its `not_after`.
- **R2.** The witness signature verifies, with the exact schema, request, challenge, controls, measurements and
  context. `900 <= expires - finished <= 10800` (the campaign's `context.expiry`, default 3600 s: long enough for
  the pre-signature native re-checks of Mathlib proofs, then for the worker to use the packet). The reviewer signs
  only before `min(expires, closes)`; when that passes with sampled re-checks still missing it exits 5 with
  `hf-sample-expired` (an alert, not a silent failure), see R5.
- **R3.** HF API record of the job (read-only token):
  - `id` is 24 hex and the status is COMPLETED;
  - sha(normalized spec: image digest, command, flavor, secret names) equals `campaign.request`;
  - `created ≤ started ≤ finished ≤ ended ≤ now`.
- **R4.** Every row has a published record with exactly that hash. Each positive record has exactly the result
  fields, repeats the case, lint, runtime and check.sh blob, says accepted, is a proof or disproof of a case with no
  `old`, lists one prebuilt olean hash per `files[1:]` entry, has a replay with guard ok and its imports, and its
  axioms are a subset of the allowed three.
- **R5.** The pre-signature sample (§7) is re-checked natively with the same verdict and lint, for the case's head
  and blob (native results are `{verdict, lint, head, blob}`; a result for another head or blob is no result).
  Every drawn `(pr, head, blob)` is stored in `--state` before it is printed, and stays pending until its native
  result is recorded (`review`, or `hf_review.py resolve`). In any later campaign, a positive with the pr, head or
  blob of a pending sample is drawn again: outliving the window (exit 5) and re-submitting the held head in a new
  campaign does not buy a fresh sample.
- **R6.** It signs `{campaign, job, report, issued, parity: reviewed, checks: [compile, guard, axioms], accepted}`.
- **R7.** Self-check: `hf_gate.evidence()` on the result must return exactly the positives. Otherwise nothing is
  published.

## 6. Keys: roles, expiry, rotation

- Two roles, never the same key. `hf_gate.trusted_keys()` already refuses a key that is listed in both roles.
- Witness key:
  - an HF Job secret, injected only into the checker job and only handed to the witness process;
  - the HF secret is readable by any job the HF account starts (audit F5), so **witness key = HF account trust**;
  - short-lived: `not_after` 7 days after listing, rotated by a PR that lists the new key before the old one
    expires.
- Reviewer key:
  - never on HF;
  - `not_after` 30 days;
  - where it lives is decision D1.
- Listing, rotating or removing a key is a PR that changes `tools/hf_trusted_keys.json`, reviewed by both
  maintainers (D3).
- A removed key stops verifying at the next main snapshot of every worker. The gate reads the list from the
  trusted main checkout on every call.

## 7. Stock re-check sample

- **Pre-signature (blocking).**
  - The rate is fixed in the binding (R0): 100 % of the positives while fewer than `--full-campaigns` (default 5)
    campaigns were signed from this state directory, then `--rate` (default 10 %), at least `--minimum` (default 2)
    (D4). The defaults are the safe side; lowering them is an explicit flag.
  - It is chosen by ranking sha256(seed : pr), seed = HMAC(reviewer secret, witness part). The secret is the
    reviewer's Ed25519 signature over a fixed domain string (deterministic, so a second call samples the same PRs).
    The job builds its own witness body, so a seed it could compute (the old sha256 of the body) could be ground
    until no forged row is sampled; this one needs the reviewer key.
  - Each sampled head is checked natively on a GitHub runner, as today with HF mode off. It must be accepted with
    the same lint hash.
  - Missing re-checks: exit 2, nothing signed.
- **After acceptance (stock, not blocking).**
  - A daily job re-checks ⌈10 %⌉ (at least 2) of all HF accepts of the last 24 h natively (`hf_review.py recheck`).
  - Seeded by fresh urandom, never by the records, and drawn once per UTC day: `recheck-<day>.json` in `--state`
    holds the seed and the chosen PRs (with lint and blob) before they are printed, so calling again cannot draw
    another sample. A day not completed (`recheck-<day>.done`) once it is over makes every later call exit 5
    (`hf-stock-recheck-missing`) until it is completed with `--day`.
  - The rate is decision D4.
- **On any mismatch** (exit 4, alert JSON):
  1. Set the repository variable `BATCH_HF_MODE=off` at once. hf_route then defers every held head, and nothing is
     accepted remotely.
  2. Commit the revoked list. `hf_review.py` writes it with the witness key removed.
  3. Re-check natively every accept that key signed. They are listed by the published records.
  4. Open a private security note.

  The reviewer refuses to sign the mismatching packet in any case.

## 8. Residual risks

- The olean loader trusts its input (compacted region). An attacker who already has code execution inside the
  check sandbox, which needs a lint bypass, could craft an olean that corrupts memory in the replay process and
  prints a fake "ok". The replay runs in a sandbox with no key and no network, and the samples (§7) are the
  backstop.
- HF account compromise implies a witness forgery. The off-HF reviewer, the job-record check (R3) and the samples
  bound it.
- GitHub admin compromise could add keys anyway (as with any main change). See D3.
- A corrupted `.olean` can make the replay hang rather than fail (the selftest's `tampered_syn_ok` case). It
  fails closed (no output is no replay), but each such file costs the witness its replay timeout (900 s default).
  A shorter timeout, scaled to the file's size, would bound this.

- **Open (review of 664b8c8, items 3 and 4).** For a plain proof the olean is not tied to its source: the replay
  proves that *some* compiled file proves the catalogued statement with allowed axioms, not that it is the PR's file
  (W2b keeps every kind where that matters native-only). And a merged statement's olean is tied to the prebuilt
  bytes measured at the witness's start, not to a hash the campaign pins: the fix is to pin the expected H3 olean
  hash of each `files[1:]` statement in `context` (built once from main by a trusted job) and make the witness
  compare. **Item 4 done (§13):** `context.oleans` = {module: sha256} is required; `campaign.py build` builds every
  statement module the cases import (merged ones staged from main as the deps phase does, `FormalConjectures.*`
  from the pinned checkout) on the GitHub runner and pins the olean Lean resolves for it; the witness never marks a
  row positive whose `statement` olean differs from the pin (`statement pin`, review). Item 3 stays open.
- **Proposal-based problems are never HF accepts.** `hf_gate.match()` refuses a root holding
  `content/proposals/`, and `policy()` only allows `reductions/`/`statements/` in `files[1:]`, while
  `proof_checkout.py --prerequisites` lists `content/proposals/<id>.json`: such a case falls back to the native check
  (fail-safe; the harness stages the proposal for lint, the witness may still mark it positive, the gate refuses).
  Steps that import a merged reduction (`OMAReductions.*`) are native-only too (`import_matches()`); the witness now
  records them as `statement deps` rows (prebuilt olean hash recorded) instead of aborting the campaign.

## 9. Decisions for Julian (and the owner)

- **D1.** Where the reviewer key lives:
  - (a) a GitHub Actions environment secret, with required reviewers and only on main;
  - (b) Julian's machine, signing by hand per campaign;
  - (c) a separate Cloudflare Worker account that is not deployed from GitHub (audit §3 recommends this for the
    witness/reservation).
- **D2.** Is a witness key held as an HF secret acceptable, given that it equals HF account trust? Or should the
  witness move off HF too (a Worker that runs W1–W6 on the published files plus its own replay)?
- **D3.** CODEOWNERS plus a "require code owner review" rule, or a push ruleset, on `tools/hf_trusted_keys.json`,
  `tools/hf_gate.py`, `tools/hf/` and `tools/check.sh`. Merger bots push directly to main, so CODEOWNERS alone does
  not gate those pushes.
- **D4.** Sample rates. Defaults now: 100 % for the first 5 campaigns, then 10 % (at least 2) before signing, and
  10 % (at least 2) daily. To confirm or change.
- **D5.** Approve H2 (the inert `OMA_OLEAN_OUT` line in check.sh) and H3 (prebuilding merged modules from main).
- **D6.** First part done: `replay_selftest.py` ran `hf_replay.lean` on Lean v4.33.1 / formal-conjectures 9097e2f9
  (HF Job 6b24d6f80b2303e81590ca7d, cpu-upgrade, about 5 min, no key, no secret), with check.sh simulated as fooled
  (always "accepted"), so every rejection comes from the replay alone. Results, all as expected:
  - accepted: `pos_erdos501` and `real_erdos1048` (merged proofs from main 530324fc, git blob ids checked;
    axioms propext, Classical.choice, Quot.sound) and `syn_ok`;
  - rejected for axioms: `syn_sorry` (sorryAx), `syn_axiom` (OMA.cheat), `syn_native` (native_decide aux axiom);
  - rejected by the guard: `syn_stmt` (statement changed) and `syn_shadow` (statement declared by the file);
  - no replay: `syn_forged` (kernel TC skipped at elaboration; the kernel replay refuses it) and
    `tampered_syn_ok` (bytes flipped; replay hung, timed out).
  Re-run after the §10 fixes (HF Job 6b24f8410b2303e815912dd8, same setup, files fetched at the fork commit
  0891c630 and sha256-checked, about 6 min): all 11 cases as expected (`all_ok`), with the new `syn_import` (an
  `import Lean` the lint does not allow) refused by the replay, `syn_forged` (now declared as importing `Lean`) still
  refused by the kernel replay, and `replay_rejects` true for syn_sorry/axiom/native/stmt/shadow. The merged proofs'
  imports (`Init`, `FormalConjectures.ErdosProblems.«501»`/`«1048»`) pass the allow-list. Under `lake env` the
  replay's search path is every package's `.lake/build/lib/lean`, the project's own and the toolchain's: H6 must list
  all of them, root-owned and read-only.
  Still to do: one shadow campaign with HF mode off, comparing its records with native verdicts.

## 10. Review of f75f819: the six items to fix before a first key

| # | Item | Fix | Test (`tests/test_hf_signer.py`, class `MustFix`) |
|---|---|---|---|
| 1 | The sample seed was sha(witness body), which the job can grind | `hf_review.sample_seed()`: HMAC(reviewer secret, witness part); `stock_recheck` seeds from urandom | `test_1_sample_seed_is_a_reviewer_secret`, `test_1_stock_recheck_seed_is_fresh_urandom` |
| 2 | The olean is not bound to the source | W2b: reductions, values and replacements are never positive; the reviewer refuses such positive records | `test_2_reductions_values_and_replacements_are_native_only` |
| 3 | The replay imported whatever the olean named | `hf_replay.lean` refuses imports other than `Init`, lint's import and `Mathlib.*` (and `import all`); the witness checks the reported list | `test_3_replay_imports_are_lint_imports_plus_mathlib`; selftest case `syn_import` |
| 4 | Statements' provenance (H3) | W5b and the checked search path (W4); H6 | `test_4_search_path_is_read_only_and_deps_are_pinned` |
| 5 | olean TOCTOU (A-B-A between hash and replay) | W5: one copy from the hashed descriptor, replayed by the witness; body may be hardlinked | `test_5_replay_reads_a_witness_owned_copy` |
| 6 | Controls: a negative control rejected by check.sh never reaches the replay, so a replay that always says "ok" passed | Pinned in `context.controls`; the witness replays the negative control's olean and requires the replay itself to refuse it (H5). D6: known-bad oleans that compile (sorry, wrong statement; on Init and on Erdős 501) and every check.sh guard form, each with a passing and a failing fixture (D7) | `test_6_controls_are_pinned_and_the_replay_rejects_the_negative`; `ReplaySelftestCases` (all three); `replay_selftest.py` |

### D7. The self-test's cases (`replay_selftest.py`)

Every case must compile to an olean (a fixture that does not compile shows nothing about the replay), and each has
two expectations: the replay's own outcome (`ok`, `reject` = replayed and refused by the guard or the axiom audit,
`none` = no replay) and the witness's `judge()` (positive or not). The fixtures import a small trusted module
`OMAFix.Stmt` (Init only), built first into the search path as an H3 prebuilt statement would be.

| check.sh guard form (`tests/test_check.py` test_statement_guard) | passes the replay | refused by the replay |
|---|---|---|
| proof `S` | `fix_proof` (positive) | `neg_fix_stmt` (another statement) |
| disproof `¬ S` | `fix_disproof` (positive) | `fix_disproof_wrong` (proves `S`) |
| value `p = OMA.answer → S` | `fix_value` (native only) | `fix_value_wrong` (no answer hypothesis) |
| reduction `H1 → H2 → S` (and without hypotheses) | `fix_reduction`, `fix_reduction_nohyp` (native only) | `fix_reduction_swapped` |
| step target (reduction proving a merged H) | `fix_step_target` (native only) | `fix_step_target_wrong` |
| step (proof of a merged H) | `fix_step` (positive) | `fix_step_wrong` |
| universe-polymorphic statement | `fix_universe` (positive) | `fix_universe_mono` (one universe only) |
| bad import | | `syn_import` (`import Lean`), `fix_import_other` (a merged module other than lint's): no replay |

Known-bad oleans, marked `control` (what the job's negative control must be): `neg_fix_sorry`, `neg_fix_stmt`,
`syn_sorry`, `syn_stmt`, and on the real cache `neg_erdos501_sorry` (the Erdős 501 statement by `sorry`: refused by
the axiom audit) and `neg_erdos501_stmt` (`True` instead of it: refused by the guard). A replay that always printed
guard "ok" with no axioms fails every one of them (`test_known_bad_oleans_must_be_refused_by_the_replay`).

Run: HF Job 6b24ff7cecc075d8acbb3e8d (cpu-upgrade, about 8 min, no key, no secret; files fetched at fork commit
3a526996 and sha256-checked): all 30 cases as expected (`all_ok`).
Re-run with the lake-free replay of H6 (HF Job 6b250f321ba84414f282fe24, cpu-upgrade, about 7 min, files fetched at
0be4c170 and sha256-checked): the toolchain's `lean --run hf_replay.lean` with the `lake env` package dirs as
LEAN_PATH, LEAN_SYSROOT = the toolchain and an empty cwd gives the same 30 results (`all_ok`), and every reported
search path entry is inside LEAN_PATH or the toolchain's lib/lean. What it showed for H6: `lake env` lists
`.lake/packages/Cli/.lake/build/lib/lean`, which does not exist in the cache (the harness must leave missing entries
out: trusted_dir refuses them); and the toolchain was refused only on the symlink `lib/libclang-cpp.so` (a
symlink's mode is always 0777), which trusted_dir now ignores (owner and target still checked). The Mathlib lib dir
took about 1 s to check. The guard's refusals are its own messages
("does not have the catalogued statement's type", "universe parameters differ", "declared by the submission"); the
two sorry controls pass the guard and are refused by the axiom audit (sorryAx). `--local` gives the same results for
the 26 cases that need no Mathlib.

### D8. Harness self-test in witness mode (`harness_selftest.py`)

`tools/hf/harness_selftest.py` runs `lts_batch_check.py --witness` end to end on HF with a throwaway witness key made
in the job (no secret, no token), taking this branch as "main" (its `tools/check.sh` has the H2 line): both pinned
controls, two merged proofs (Erdos1048 `r_le_one`, and the Erdos1003 R1.H1 step, which imports a merged reduction and
so has one H3 dep) and two forged cases (Erdos1048 by the upstream `sorry` declaration; Erdos1003 R1.H1 through a
shadowing `OMA.OMA.…H1`). The job checks the wire's signature, both measurements and each row against its record.

- Job 6b250a3e1ba84414f282f357 (fork 88df7b61): stopped at the positive control. The deps phase built nothing (the
  deps uid had no `safe.directory`), and the deps project's `.git` pointer file made check.sh's template copy fail.
- Job 6b250dfe1ba84414f282fbec (fork da7b6211, both fixed; cpu-upgrade, about 6 min): `all_ok`. Deps phase built
  the 3 modules in 53 s; `lake env` search path = the 8 package lib dirs, `/w/deps/.lake/build/lib/lean` and the
  toolchain's, all passing `trusted_dir`. Controls: positive accepted and positive; negative rejected by check.sh
  (sorryAx) and by the replay. Cases: 1048 and the 1003 step positive (replay guard ok, axioms the allowed three,
  the step's dep olean hash recorded); both forged cases review (check.sh: sorryAx; guard "does not have the
  catalogued statement's type"). The replay of check.sh's own olean (with `oma_guard.lean` inserted) works.
- Job 6b25108e1ba84414f2830105 (fork 39bdd3b7, the retried case's record now has its pr; about 10 min, of which
  4 min fetching main from GitHub): `all_ok` again, same verdicts (`verdicts_sha256` 85bd7fa3…).

Still open from the review's "should fix" list (items 7-10, 12): not changed here. Item 11 is fixed in §11.

## 11. Review of 5ad826c: what was fixed

| Item | Fix | Test (`tests/test_hf_signer.py`, class `MustFixR3`, unless noted) |
|---|---|---|
| A. Online re-roll oracle | R0: the reviewer binds one witness part and job id per campaign in its own state before printing a sample; default sample per D4 | `test_A_one_witness_part_per_campaign`, `test_A_sampling_defaults_follow_D4` |
| B. Replay runtime environment | H6: no lake; the toolchain `lean` with explicit LEAN_PATH/LEAN_SYSROOT, empty cwd, always under the measured lts_sandbox.py; trusted_file/trusted_dir on every executable, hf_replay.lean and the toolchain at start, per replay and at the end | `test_B_replay_is_the_toolchain_lean_in_the_measured_sandbox_without_lake`; HF selftest (D6) |
| Item 4 gaps | W5b: dependency olean = the file Lean resolves for the statement module, hash from the start; `statement` recorded (FormalConjectures too); the reviewer checks it | `test_4b_statement_olean_is_the_one_the_replay_imports`, `test_4_search_path_is_read_only_and_deps_are_pinned` |
| Should-fix 11 (DoS) | W5c: strict decode; non-dict lint/verdict, NaN, Infinity, bad JSON: a `review` row, not a crash | `test_11_bad_sandbox_json_is_a_review_row_not_a_crash` |
| Gate defense in depth | `match()` refuses `old`, `skipAxiomsOf` and anything outside `proofs/` | `tests/test_hf_gate.py` `test_hf_accepts_only_new_plain_proofs`, `test_hf_never_accepts_a_replacement` |
| Path checks | W5c: `open_nofollow` on every component | `test_paths_refuse_symlinks_in_any_component` |

## 12. Review of 664b8c8 and the integration with the harness (claude/hf-e2e-r1)

| Item | Fix | Test |
|---|---|---|
| 1 (must) re-roll by expiry | samples kept across campaigns in `--state`; pending ones are drawn again; expiry with pending = exit 5 `hf-sample-expired`; window `context.expiry`, default 3600 s, gate bounds 900-10800 | `MustFixR4.test_1_…` |
| 2 native results not tied to head | `{verdict, lint, head, blob}` compared with the case | `MustFixR4.test_2_…` |
| 5 reduction prerequisite aborted the campaign | `merged_module()`; `statement deps` row; any other per-case fault is a `witness error` row | `MustFixR4.test_5_…` |
| 6 recorded statement vs replay | the replay refuses an olean that does not import lint's module; witness and reviewer require it in `imports` | `MustFixR4.test_6_…` |
| 7 stateless stock re-check | one sample per UTC day in `--state`; a missed day alerts | `MustFixR4.test_7_…` |
| nits | replay stdout read through a bounded tail (`bounded_run`); `measure()` hashes the resolved file without following links, bounded | `MustFixR4.test_nits_…` |
| harness gaps | replay.json is `{python, toolchain, search_path, timeout, nproc}`; runtime measures `python3` and the toolchain `lean`; missing search-path dirs and the toolchain lib/lean are left out (the replay adds it once); `--keep-lint`, `--cache-restored` | `tests/test_hf_harness.py` |
| gate `«»` imports | `import_matches()` accepts `FormalConjectures` parts written `«[A-Za-z0-9_]+»` (every numbered Erdős problem; before, none of them could be an HF accept) | `test_formal_conjectures_imports` |

### D9. End-to-end self-test (`harness_selftest.py`)

harness (witness mode) -> witness wire -> `hf_review.py review` (throwaway reviewer key, R3 job record and R5 native
results simulated in the job) -> `hf_gate.evidence()` + `match()` per case in a local repository built from main.
Run: HF Job 6b252dee1ba84414f2832e40 (cpu-upgrade, about 12 min, no secret, no token; files fetched at ef173e6c and
sha256-checked): `all_ok`. Controls as expected (positive positive; negative rejected by check.sh, sorryAx, and by the
replay). Case 1 (Erdos1048 r_le_one): positive, statement `FormalConjectures.ErdosProblems.«1048»` recorded, sampled
by the reviewer (100 %: first campaign), signed, gate `evidence()` + `match()` accepted. Case 2 (Erdos1003 R1.H1):
check.sh and the replay accept it (guard ok, allowed axioms, the reduction's prebuilt olean hash recorded), row
`review` (`statement deps`: native only), gate refused. Cases 3 (sorry) and 4 (shadow): rejected by check.sh, review,
gate refused. Adversarial: a reviewer-signed accept of every row, and the positive with swapped bytes, both refused
by the gate. The replay's search path lists the toolchain's lib/lean once and no missing directory.

## 13. The campaign (trusted side): `tools/hf/campaign.py`, `.github/workflows/hf-campaign.yml`

Off unless all of: repository variable `BATCH_HF_MODE == 'reuse'`, keys listed in `tools/hf_trusted_keys.json`
(both roles), the workflow running on main of lefttosolve2/open-math-agents. Every 6 h (or by hand, `max_cases`):

1. **build** (contents/pull-requests read; `GH_TOKEN` in the listing step only). The oldest open pull requests;
   kept only what `hf_gate.match()` can accept: one added `proofs/` file, not draft/`[infra]`/`[batch]`, not a step
   (`.R<n>.H<k>`), not a value problem (`data/placeholders.json`), not on main (`old`), no proposal, first import =
   the problem's FormalConjectures module or one merged `statements/` module with `import Mathlib` only, body
   readable and at most 1 MiB, path/head unique. At most 24 cases (policy allows 48). H3: every imported statement
   module is built from main and the pinned formal-conjectures (warm Lean cache, `fail-on-cache-miss`) and its
   olean sha256 goes to `context.oleans`; a case whose olean does not build is left out. Runtime pinned
   (`campaign.runtime` = measure of: toolchain `lean`, the image's `python3` (by digest), `check.sh`,
   `lts_sandbox.py`, `hf_replay.lean`, `hf_witness.py`, `lts_batch_check.py`, `campaign.py`; values: image digest,
   main, fc, toolchain id, Mathlib rev, cache). `campaign.request` = sha of R3's normalized job spec
   `{image (pinned by digest), command, flavor, secrets: sorted names}`. The command is a bootstrap that fetches the
   code files at main's commit (= `context.base`, an argument of the command) and checks their sha256 before running
   `campaign.py job`; its last argument is a random ticket. The HF job has no env variable.
2. **stage** (contents write): `bundle.json` (campaign, context, runtime spec, case bodies) -> `hf-receipts`
   `jobs/<ticket>.json` (write-once; `campaign.py push` refuses main). The job accepts that bundle only if its
   campaign's `request` is the hash of the job's own command and `context.base` is the command's commit.
3. **launch** (environment `hf-campaign`): checks the campaign again (`hf_gate.policy`, request hash, the secret
   is the campaign's witness key), runs the HF job in `Left-To-Solve` (cpu-upgrade, 4 h timeout, bucket
   `Left-To-Solve/lean-audit-staging` read-only, `LTS_WITNESS_KEY` passed as a job secret by name), waits. The job
   holds no token; after the harness exits it prints `witness.wire` and `records.jsonl` as framed log lines.
4. **collect** (a separate step, `HF_TOKEN` only, no key): reads the log, checks the witness signature, request,
   challenge, measurements and every record; uploads the artifact `hf-witness` (campaign.json, context.json,
   witness.wire, records.jsonl, job_id, job.json (R3), hold.txt), the reviewer's input (claude/hf-reviewer-r1).
5. **publish** (contents write): `witness/<pin>/` on `hf-receipts`. The reviewer (D1, not automated here) then
   writes `campaigns/<pin>.json`; `BATCH_HF_CAMPAIGN_SHA256`/`BATCH_HF_HOLD` point batch-check.yml at it.

To turn on: list the keys; repository variable `BATCH_HF_MODE=reuse`; environment `hf-campaign` (main only, required
reviewers advised) with secrets `HF_CAMPAIGN_TOKEN` (fine-grained HF token: Jobs in `Left-To-Solve`, read the
bucket) and `LTS_WITNESS_KEY`; optional variables `HF_CAMPAIGN_IMAGE`, `HF_CAMPAIGN_MAX_CASES`,
`HF_WITNESS_PUBLIC_KEY`, `HF_REVIEWER_PUBLIC_KEY`. Risk: a statement olean built on GitHub may differ byte for byte
from the HF build (not yet measured); a mismatch is a `statement pin` review row, never a positive. Tests:
`tests/test_hf_campaign.py`.
