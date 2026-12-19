# pr_ledger_put: the PR ledger's probe, invalidate and put contract (contract 10; sender r11)

The sender is `tools/pr_ledger.py` (workflow `.github/workflows/pr-ingest.yml`). The site's receiver is the queue
Worker's `pr_ledger_put` action and its accept-time reader. `tests/test_pr_ledger.py` `FakeSite` implements the
site's side of this contract strictly, and the sender's tests run against it: it is the reference implementation,
and a receiver is correct when it answers the test vectors of section 11 as `FakeSite` does (the tests run that
block verbatim). A receiver that does not answer `contract: 10` gets no put at all (the sender ALERTs `refused` and
stops putting for the run).

**Contract 10 vs 9.** Contract 10 is contract 9 plus the receiver's **invalidation epoch** (shadow-accept r5,
`5cc21a8`, D1 migration `0013_pr_ledger_epoch.sql`): every answer carries `epoch`, every invalidate adds 1, every
chunk must send the `epoch` its sender read, a chunk without it is a 400 and a chunk of another epoch is a 409
`stale_epoch` (first, on any part). A seed's final chunk now **replaces** the site's rows (section 3.5), so a seed
carries only held paths. The site's main is usable only with a `main_observed_at` that is set and not in the future.

**The invariant.** A site file path is never read as ledger-free while any of these may still land it on main: an
open PR; a closed PR (a reopen is always possible); a merged PR whose merge commit is not in the site's usable main
and whose final blob for that path that main does not have. When the ledger is unsure, the site reads UNKNOWN
(`pr_ledger_unknown`: the site defers), never "no open PR".

**One release rule, applied by the site, and one retirement bound to the site's answer.** The sender never turns a
hold into "free" because of a PR's state, a timeout or its own idea of the site's main. A row the sender marks
`merged` reads free only when the site's own usable main has that path at the row's `blob` (or lacks the path, when
`blob` is null), checked by the site at every read (section 6). A merged PR whose merge commit the site's usable main
contains (GitHub ancestry against the `mainSha` of a probe made in the same cycle) is **retired** by the sender: it
can land nothing more, and its paths are put again without it. Every other hold stays until the PR's own record
changes (a push, a re-add) or an operator releases a closed PR (section 8).

## 1. Transport and identity

- `POST {OMA_SITE}/api/queue`, `Content-Type: application/json`. `OMA_SITE` must be `https://host[:port]` (no path,
  no plain http); default `https://lefttosolve.com`.
- Body at most 512,000 bytes. The sender keeps the rows of one request at most 400,000 bytes and 2,000 rows.
- `action: "pr_ledger_put"` and `oidc`: a GitHub Actions OIDC token, audience `lefttosolve.com` (the only `audience`
  query parameter of the token request), whose `workflow_ref` is
  `<repository>/.github/workflows/pr-ingest.yml@refs/heads/main`. That token is accepted for `pr_ledger_put` only. The
  site verifies it before reading anything else in the body.

## 2. Requests

Every request also carries `action` and `oidc` (section 1). Exactly one of the three shapes below; **any other field,
or a missing one, is a 400** (a sender/receiver mismatch must be loud).

### 2.1 Probe

```json
{"probe": true}
```

Changes nothing. Answer 200 (section 4). `probe` must be `true`. The sender probes at the start of every put cycle:
its chunks carry that answer's `epoch`, and its main binding (section 9) uses that answer's `mainSha`.

### 2.2 Invalidate

```json
{"invalidate": true, "reason": "catch-up-unproven"}
```

`reason` matches `^[a-z][a-z0-9-]{0,39}$` (for the site's log). In one transaction: `epoch = epoch + 1`,
`seeded = false` and `next_part = null` (the generation in flight, if any, is dead: its later chunks get 409). `gen`,
`done_gen`, `through` and the rows are kept. From then on the reader reads UNKNOWN until the final chunk of a later
**seed** generation (a complete publication) sets `seeded` again; deltas get 409 `seed_required`, and any chunk
prepared before the invalidate gets 409 `stale_epoch`. Answer 200 (section 4), which must show `seeded: false` and
an `epoch` greater than the sender's last known one.

The sender invalidates whenever it cannot publish what it has: no complete sweep from 040's `from_sweep` on (so also
right after the 040 upgrade), no catch-up committed after the last complete sweep, a live PR whose paths are not all
known (`hidden`), the store unreadable (`store-unreadable`), 040 missing or not granted (`no-040`), the site's main
not usable or not verified (`no-usable-main`, `main-unverified`, `main-not-descendant`), any failed step of the cycle
(`catch-up-unproven`, `step-failed`, `budget`, `throttled`) and a run that ends on an error or a signal
(`run-aborted`). It posts one invalidate and then nothing until it can put a seed; anything posted after it (or an
answer lost) makes the next doubt invalidate again.

Sender r11 (the wire is unchanged): an invalidate counts only when its answer shows `seeded: false` and an `epoch`
greater than the one the sender read before posting it; a sender that has not probed in this run probes first. It
trusts an earlier acknowledgement only while its latest answer still shows `seeded: false` at that same epoch (a seed
or invalidate by another sender clears it; a doubt then probes before deciding). A run that ends owing an
acknowledged invalidate exits 7. When `.github/pr-ingest` is anything but `shadow` (a stop, and the step before a
040 reset) the workflow runs the sender's shutdown: a probe, then (if the site is still seeded) an invalidate with
reason `ledger-off`; the job fails unless the site acknowledged it (or answered 404).

### 2.3 Chunk

One put is one **generation** (`gen`) of 1..n **chunks** (`part` 0..parts-1), sent in order, one request each.

```json
{"gen": 1766102400123, "part": 0, "parts": 3, "seed": true, "base_gen": null, "final": false,
 "through_at": null, "epoch": 4,
 "rows": [{"path": "proofs/x.lean", "filing_at": "2026-12-01T10:00:00.000Z", "pr": 123, "merged": false, "blob": null},
          {"path": "proofs/m.lean", "filing_at": "2026-12-02T09:00:00.000Z", "pr": 124, "merged": true,
           "blob": "0123456789abcdef0123456789abcdef01234567"}]}
```

| Field | Type | Rule |
|---|---|---|
| `gen` | integer, 1..2^53-1 | Part 0 must have `gen` greater than the site's `gen`. The sender uses max(site gen + 1, now in ms). |
| `part`, `parts` | integers | 0 <= `part` < `parts`. `parts` is fixed by part 0. |
| `seed` | boolean | Same on every chunk of a gen. `true`: every path some live PR holds (the seed replaces the site's rows). `false`: a delta (every path of the PRs re-recorded since the last put, null rows included). |
| `base_gen` | integer or null | Seeds: `null`. Deltas: the site's `doneGen` the delta builds on. Same on every chunk. |
| `final` | boolean | Must equal (`part == parts - 1`). |
| `through_at` | ISO 8601 UTC (ms) or null | Final chunk: the claim (section 9), required, at most now + 5 min. Non-final chunk: must be `null`. |
| `epoch` | integer >= 0 | The `epoch` of the answer the sender read before preparing the generation (its probe). Every chunk. |
| `rows` | array, at most 2,000 | Each path once (section 2.4). |

### 2.4 Row

Exactly the five keys `path`, `filing_at`, `pr`, `merged`, `blob`.

| Key | Type | Rule |
|---|---|---|
| `path` | string | `^(proofs\|statements\|reductions)/[A-Za-z0-9_.'-]+\.lean$` |
| `filing_at` | ISO ms or null | The earliest filing among the PRs that hold the path; null: none holds it. |
| `pr` | integer > 0 or null | That PR. Set exactly when `filing_at` is set. |
| `merged` | boolean | `true` only when every PR holding the path is merged and the latest of those merges is known (one merge, or merges in the same second that leave the same blob); it then needs `filing_at`. |
| `blob` | 40 lowercase hex or null | Only when `merged`: the git blob id of the path at that latest merge commit (its final blob, read after the merge); `null` with `merged`: that merge deleted the path. Must be null when `merged` is false. |

## 3. What the site does with a chunk

Site state (one row): `through`, `seeded`, `gen`, `done_gen`, `next_part` (null: no generation open), `gen_seed`,
`gen_parts`, `gen_base`, `epoch`. Each request is handled in **one D1 transaction** (or a batch whose every write is
conditioned on the state it read), after OIDC verification. On any 400 or 409 nothing changes: no row, no state.

1. **400** (malformed) when: a field is missing or unknown (request or row; `epoch` is required on every chunk); a
   type is wrong; `part` is out of range; `final` != (`part == parts - 1`); `through_at` is missing or unparsable on
   the final chunk, non-null on a non-final one, or more than 5 min ahead of the site's clock; `base_gen` is set on a
   seed or missing on a delta; a row breaks section 2.4 (path shape, a path twice, `filing_at`/`pr` not both set or
   both null, `merged` without a filing, `blob` without `merged` or not 40 hex); more than 2,000 rows.
2. **409** (order), body `{"error": "<code>"}`, checked in this order:
   - any part: `epoch != state.epoch` [`stale_epoch`] (contract 10: prepared before an invalidate);
   - `part == 0`:
     - `gen <= state.gen` [`stale_gen`];
     - delta and `state.seeded == false` [`seed_required`] (never seeded, or invalidated);
     - delta and `state.gen != state.done_gen` [`gen_in_flight`] (a delta never takes over an incomplete
       generation; only a seed does);
     - delta and `base_gen != state.done_gen` [`base_gen`].
   - `part > 0`: `state.next_part` is null, or any of `gen != state.gen`, `part != state.next_part`,
     `seed != state.gen_seed`, `parts != state.gen_parts`, `base_gen != state.gen_base` [`out_of_order`].
3. If `part == 0`: `state.gen = gen`, `gen_seed = seed`, `gen_parts = parts`, `gen_base = base_gen`. Then
   `state.next_part = part + 1`.
4. Stage every row (it replaces that path's `filing_at`, `pr`, `merged` and `blob` when the generation completes).
   `applied = rows.length`.
5. If `final`: the generation's rows reach the ledger; **a seed replaces the whole ledger** (a path the seed did not
   carry has no row afterwards; contract 10); `done_gen = gen`; `next_part = null`; a seed sets `seeded = true` and
   `through = through_at` (its own claim, even when older than the previous one: a store reset is published as it
   is); a delta upserts its rows and sets `through = max(through, through_at)`.
6. Answer 200 (section 4).

## 4. Answer (every 200: probe, invalidate or chunk)

```json
{"ok": true, "contract": 10, "applied": 1, "throughAt": "2026-12-18T21:58:00.000Z", "seeded": true,
 "gen": 1766102400123, "doneGen": 1766102400123, "mainSha": "0123456789abcdef0123456789abcdef01234567", "epoch": 4}
```

Every key is required (`mainSha` too: explicit `null`).

| Field | Type | Meaning |
|---|---|---|
| `contract` | integer | `10`. Anything else: the sender puts nothing (ALERT). |
| `applied` | integer | Rows written by this request (0 for a probe or an invalidate). |
| `throughAt` | ISO ms or null | `through` (null while unset). |
| `seeded` | boolean | A seed's final chunk applied since the last invalidate. |
| `gen` | integer >= 0 | The last generation whose part 0 was applied (0: none). |
| `doneGen` | integer, 0 <= doneGen <= gen | The last generation whose final chunk was applied. `gen > doneGen`: one in flight. |
| `mainSha` | 40 hex or null | The site's main commit **when usable** (section 7); `null` when the site has no usable main. |
| `epoch` | integer >= 0 | Invalidates so far. |

The sender treats a missing or malformed field as no answer (`busy`: re-probe, seed next cycle). It checks that a
chunk's answer shows `applied == rows`, `gen` = its gen, `epoch` = its epoch, `doneGen` = its gen after the final
chunk (the previous `doneGen` before it) and `seeded` after the final chunk; otherwise `partial` (seed next).

## 5. Other status codes, and what the sender does

401/403 (OIDC), 404 (the action is off: the sender stops putting for the run, recording goes on), 413 (body too
large), 429/5xx (transient). The sender: 400/401/403/413 stop its puts for the run (ALERT); 409 re-probes and
seeds; 429/5xx/no answer re-probe and seed next cycle (a chunk may have landed unanswered; the next doubt
invalidates again).

## 6. How the site reads the ledger (accept transaction, after signature verification)

The ledger is **UNKNOWN** unless all of these hold:

- `seeded` (no invalidate since the last complete seed);
- `gen == done_gen` (no generation in flight; an abandoned one stays in flight until a later seed completes);
- `through` is set and now - `through` <= 60 min;
- `receipt.received_at <= through`;
- the site's main is **usable** (section 7).

When known, per path: no row, or a row with `filing_at` null: "no open PR". A row with `merged: true`: "no open PR"
if the usable main has the path at exactly `blob` (`blob` null: the usable main lacks the path); otherwise it is a
filing. Any other row is a filing. A filing is `earlier_pr` when `filing_at` <= `receipt.received_at` (ties count as
earlier). The sender files every newly seen hold strictly after any claim it can have published (section 9), so a
receipt a claim covered is never outranked by a hold that began after it.

## 7. The site's usable main

The site keeps its view of main (main_state / main_sync): a commit `main_sha`, the git blob id of every
`proofs|statements|reductions` path in it, and `main_observed_at`, the last time the site confirmed that `main_sha`
was GitHub's main head. The main is **usable** while `main_observed_at` is set, not after now, and now -
`main_observed_at` <= **30 min** (`MAIN_USABLE`, `tools/pr_ledger.py`). A missing or future `main_observed_at` is never
usable. Not usable: the reader reads UNKNOWN (section 6) and answers carry `mainSha: null` (the sender then
invalidates: `no-usable-main`).

Why 30 min: a usable main contains every merge older than about 30 min. The store's first catch-up after a reset lists
merged PRs back to 60 min (`MERGE_LOOKBACK` >= `MAIN_USABLE` + 2 x 120 s), and later catch-ups record every merge
after that. The first main the sender verifies after a reset is a usable main probed **after that first catch-up
committed** (r11: no main is verified, and nothing retired, before it), so it contains every merge older than the
lookback; every later site main must contain it (section 9). So a merge the usable main may lack is always in
the rows (as `merged`), held until the site has it. A site that cannot compare blob ids must treat every `merged`
row as a filing (safe; merged paths then stay held until retired).

## 8. Operator actions

**Release a closed PR.** The ledger never releases a closed PR (a reopen is always possible). An operator who
decides a closed PR will not be reopened (a spam PR, a PR over GitHub's file cap that hides its paths) may release
it in the store:

```sql
UPDATE merger_handoff.pr_ingest_gone g SET released_at = now() FROM merger_handoff.pr_ingest_pr r
WHERE g.pr = <N> AND r.pr = g.pr AND r.observed_at = g.observed_at AND g.state = 'CLOSED';
```

The next seed (or a delta naming the PR) puts its paths without it. The release stands until the ledger reads the PR
again, which it does whenever the PR is updated (r11: a reopen and close between two catch-ups cannot be told from a
comment, so any update ends the release). The read records it again with **new** filings (greatest(createdAt, the
certified floor + 1 ms, section 9) for every path); if it is still closed, release it again.

**Stop, or reset the store.** Switch `.github/pr-ingest` to `off` and wait for a pr-ingest run that ends green
in that mode (r11): the site then reads UNKNOWN (acknowledged). Only then re-apply 040 or work on the store; switch
back to `shadow` afterwards (the next run seeds after a full sweep and catch-up).

**Re-anchor after a main rewind.** When the site's usable main stops containing the last main the sender verified
(`pr_ingest_ledger.verified_main`), the sender invalidates the site (`main-not-descendant`) every cycle. If GitHub's
main was really rewound, restart the ledger's coverage (040's reset is the simple way: re-apply 040 after
`UPDATE merger_handoff.pr_ingest_ledger SET revision = 3;`); clearing `verified_main` alone would trust merges the
store never recorded.

## 9. What the sender guarantees (r11)

- **One sender**: the `pr-ingest` concurrency group and a file lock.
- **Certified time**: every "now" the ledger turns into a bound, a claim or a filing is min(runner clock, database
  clock). A ledger sweep's tail is least(`scan_started`, its first page's certified time) - 120 s.
- **The claim** (`through_at` of a final chunk) is min(store watermark, certified now - 120 s), floored to the ms.
  Every (PR, path) association that existed at or before it is in the gen's rows or already on the site. The store's
  watermark only moves by a complete sweep or a catch-up that settled (a single-request pass) and read every listed
  PR (open, closed or merged) by number; a PR a by-number read cannot return fails the catch-up.
- **Filing times**: the floor is `pr_ingest_ledger.caught_up_through` + 1 ms: the last claim a committed catch-up
  certified (r11; NULL, no floor, until the first catch-up commits, and never the bound of the sweep or catch-up
  being certified, so the first seed files every PR it finds, merged and closed ones included, at its createdAt). A
  PR's createdAt for the paths of its first observation, except that a PR never listed before (or released and
  read again) is filed at greatest(createdAt, floor); a path new to a PR seen with a complete list, or back after a
  complete list did not show it, at greatest(createdAt, that listing's request time - 120 s, floor). Never later
  than the push. A filing is moved after a claim only when that claim certified the PR could not have been holding
  the path then (not open into main, or that path not in its complete list); a claim the sender published from a
  sweep page alone (no catch-up since) does not move the floor, so such filings stay earlier (held), never later.
- **Holds**: open PRs; closed PRs (also ones opened and closed between two catch-ups; never released except section
  8); PRs open into another branch; renamed paths on both sides (REST `previous_filename`, r11: the PR's head read
  after those pages must be the GraphQL list's head, else the read fails and is retried); merged PRs, recorded with
  their final list and blob ids read after the merge (freed by the site, section 6, or retired, below).
- **Merged rows**: `merged: true` only when every hold of the path is a merged PR and the latest merge is known;
  merges in the same second with different blobs, or any open or closed hold beside them, give a plain filing.
- **Retirement and the verified main**: each cycle the sender probes; the site's `mainSha` M must contain the last
  verified main (GitHub REST compare: ahead or identical), else the site is invalidated (a compare GitHub refuses for
  a rate limit or the budget is the run's `throttled` / `budget` doubt, r11); M then becomes the verified main (r11:
  the first one only after the store's bootstrap catch-up committed), and each unretired merged PR whose merge commit M contains (30 compares a cycle, rotating; each pair once a
  run) is retired. A merged PR over GitHub's 3,000-file cap keeps the ledger unknown until it is retired.
- **Seeds**: the first put of a run, after any invalidate, after a complete sweep (which itself waits for a catch-up
  begun after it), after any store write that raised, after a 409, 429/5xx/no answer, a partial answer, or whenever
  the site's state shows a generation in flight or a `through` ahead of the store's claim. A seed carries the held
  paths only. Otherwise a delta (the paths of the PRs re-recorded or retired since the last put) with `base_gen` = the
  site's `doneGen`.

## 10. What the receiver must implement (vs shadow-accept r5 `5cc21a8`)

`5cc21a8` already implements contract 9 and the epoch exactly as above: `epoch` in every answer (D1
`pr_ledger_c9_head.epoch`, `0013_pr_ledger_epoch.sql`), +1 per invalidate, `epoch` required on every chunk (400
without), 409 `stale_epoch` first on any part (also inside the write), and the usable-main gate refusing a missing or
future `observed_at`. Two changes remain:

1. **Answer `contract: 10`** (`PR_LEDGER_CONTRACT`; it answers 9). Until then this sender puts nothing (ALERT
   `refused`): a deliberate gate, so a receiver without the epoch never gets a put.
2. **A seed's final chunk replaces the ledger** (section 3.5): delete the `pr_ledger_c9_rows` whose path the seed's
   generation did not stage, in the publishing batches, before `seeded` is set. `5cc21a8` upserts only. Without it
   the only harm is liveness: a path freed while the site was invalidated keeps its old hold (never a false free).

## 11. Test vectors

The block below is the contract's test suite, run verbatim by `tests/test_pr_ledger.py`
(`ContractVectorTest`) against `FakeSite`. A receiver passes when it answers each line the same way. One JSON object
per line, applied in order to one site:

- start: empty state (`gen 0`, `doneGen 0`, `seeded false`, `epoch 0`), the site's clock at `now`, a usable main
  (`main_sha` 40 x `e`, confirmed at `now`) without any path;
- `main` (optional, before the request): `{"blobs": {path: blob}}` sets the usable main's blobs, `{"observed": X}`
  sets `main_observed_at` to X minutes before now (negative: in the future; null: missing);
- `request` (optional): the body sent (with `action` and `oidc` added by a real sender); `status`: 200, 400 or 409;
  `error`: the 409 code; `answer`: keys the 200 answer must have with these values;
- `read`: what the reader answers for a receipt received at `through` (`"unknown"`, or path -> filing / null).

<!-- contract-10-vectors -->
```jsonl
{"n": 1, "now": "2026-12-18T12:00:00.000Z", "request": {"probe": true}, "status": 200, "answer": {"seeded": false, "gen": 0, "doneGen": 0, "contract": 10, "epoch": 0, "mainSha": "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee"}}
{"n": 2, "request": {"probe": true, "x": 1}, "status": 400}
{"n": 3, "request": {"gen": 1, "part": 0, "parts": 1, "seed": false, "base_gen": 0, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "epoch": 0, "rows": []}, "status": 409, "error": "seed_required"}
{"n": 4, "request": {"gen": 1, "part": 0, "parts": 1, "seed": true, "base_gen": null, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "epoch": 0, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}]}, "status": 200, "answer": {"doneGen": 1, "seeded": true, "applied": 1}, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z"}}
{"n": 5, "request": {"gen": 10, "part": 0, "parts": 3, "seed": true, "base_gen": null, "final": false, "through_at": null, "epoch": 0, "rows": [{"path": "proofs/a.lean", "filing_at": null, "pr": null, "merged": false, "blob": null}]}, "status": 200, "answer": {"gen": 10, "doneGen": 1}, "read": "unknown"}
{"n": 6, "request": {"gen": 11, "part": 0, "parts": 1, "seed": false, "base_gen": 1, "final": true, "through_at": "2026-12-18T11:41:00.000Z", "epoch": 0, "rows": []}, "status": 409, "error": "gen_in_flight", "read": "unknown"}
{"n": 7, "request": {"gen": 10, "part": 1, "parts": 3, "seed": true, "base_gen": null, "final": false, "through_at": "2026-12-18T11:40:00.000Z", "epoch": 0, "rows": []}, "status": 400, "read": "unknown"}
{"n": 8, "request": {"gen": 12, "part": 0, "parts": 1, "seed": true, "base_gen": null, "final": true, "through_at": "2026-12-18T11:42:00.000Z", "epoch": 0, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}, {"path": "proofs/b.lean", "filing_at": "2026-12-18T10:30:00.000Z", "pr": 6, "merged": false, "blob": null}]}, "status": 200, "answer": {"doneGen": 12, "seeded": true}, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z", "proofs/b.lean": "2026-12-18T10:30:00.000Z"}}
{"n": 9, "request": {"invalidate": true, "reason": "hidden"}, "status": 200, "answer": {"seeded": false, "epoch": 1, "applied": 0}, "read": "unknown"}
{"n": 10, "request": {"gen": 13, "part": 0, "parts": 1, "seed": false, "base_gen": 12, "final": true, "through_at": "2026-12-18T11:43:00.000Z", "epoch": 1, "rows": []}, "status": 409, "error": "seed_required", "read": "unknown"}
{"n": 11, "request": {"gen": 13, "part": 0, "parts": 1, "seed": true, "base_gen": null, "final": true, "through_at": "2026-12-18T11:43:00.000Z", "epoch": 0, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}]}, "status": 409, "error": "stale_epoch", "read": "unknown"}
{"n": 12, "request": {"gen": 13, "part": 0, "parts": 1, "seed": true, "base_gen": null, "final": true, "through_at": "2026-12-18T11:43:00.000Z", "rows": []}, "status": 400, "read": "unknown"}
{"n": 13, "request": {"gen": 13, "part": 0, "parts": 1, "seed": true, "base_gen": null, "final": true, "through_at": "2026-12-18T11:43:00.000Z", "epoch": 1, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": true, "blob": "0123456789abcdef0123456789abcdef01234567"}, {"path": "proofs/b.lean", "filing_at": "2026-12-18T10:30:00.000Z", "pr": 6, "merged": false, "blob": null}]}, "status": 200, "answer": {"doneGen": 13, "seeded": true, "epoch": 1}, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z", "proofs/b.lean": "2026-12-18T10:30:00.000Z"}}
{"n": 14, "main": {"blobs": {"proofs/a.lean": "0123456789abcdef0123456789abcdef01234567"}}, "read": {"proofs/a.lean": null, "proofs/b.lean": "2026-12-18T10:30:00.000Z"}}
{"n": 15, "request": {"gen": 14, "part": 0, "parts": 1, "seed": true, "base_gen": null, "final": true, "through_at": "2026-12-18T11:44:00.000Z", "epoch": 1, "rows": [{"path": "proofs/c.lean", "filing_at": "2026-12-18T11:00:00.000Z", "pr": 7, "merged": false, "blob": null}]}, "status": 200, "answer": {"doneGen": 14}, "read": {"proofs/a.lean": null, "proofs/b.lean": null, "proofs/c.lean": "2026-12-18T11:00:00.000Z"}}
{"n": 16, "request": {"gen": 15, "part": 0, "parts": 1, "seed": false, "base_gen": 14, "final": true, "through_at": "2026-12-18T11:45:00.000Z", "epoch": 1, "rows": [{"path": "proofs/c.lean", "filing_at": null, "pr": null, "merged": false, "blob": null}]}, "status": 200, "answer": {"doneGen": 15, "throughAt": "2026-12-18T11:45:00.000Z"}, "read": {"proofs/c.lean": null}}
{"n": 17, "main": {"observed": 31}, "request": {"probe": true}, "status": 200, "answer": {"mainSha": null}, "read": "unknown"}
{"n": 18, "main": {"observed": null}, "request": {"probe": true}, "status": 200, "answer": {"mainSha": null}, "read": "unknown"}
{"n": 19, "main": {"observed": -10}, "request": {"probe": true}, "status": 200, "answer": {"mainSha": null}, "read": "unknown"}
{"n": 20, "main": {"observed": 5}, "request": {"probe": true}, "status": 200, "answer": {"mainSha": "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee"}, "read": {"proofs/c.lean": null}}
{"n": 21, "request": {"gen": 16, "part": 0, "parts": 1, "seed": false, "base_gen": 15, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "epoch": 1, "rows": [{"path": "proofs/a.lean", "filing_at": null, "pr": null, "merged": false, "blob": "0123456789abcdef0123456789abcdef01234567"}]}, "status": 400}
{"n": 22, "request": {"gen": 16, "part": 0, "parts": 1, "seed": false, "base_gen": 15, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "epoch": 1, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": "0123456789abcdef0123456789abcdef01234567"}]}, "status": 400}
{"n": 23, "request": {"gen": 16, "part": 0, "parts": 1, "seed": false, "base_gen": 15, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "epoch": 1, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null, "x": 1}]}, "status": 400}
{"n": 24, "request": {"gen": 16, "part": 0, "parts": 1, "seed": false, "base_gen": 15, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "epoch": 1, "rows": [], "x": 1}, "status": 400}
```
