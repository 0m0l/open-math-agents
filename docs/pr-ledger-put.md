# pr_ledger_put: the PR ledger's probe, invalidate and put contract (r9, contract 9)

The sender is `tools/pr_ledger.py` (workflow `.github/workflows/pr-ingest.yml`). The site's receiver is the queue
Worker's `pr_ledger_put` action and its accept-time reader. `tests/test_pr_ledger.py` `FakeSite` implements the
site's side of this contract strictly, and the sender's tests run against it: it is the reference implementation,
and a receiver is correct when it answers the test vectors of section 11 as `FakeSite` does. A receiver that does
not answer `contract: 9` gets no put at all (the sender ALERTs `refused` and stops putting for the run).

**The invariant.** A site file path is never read as ledger-free while any of these may still land it on main: an
open PR; a closed PR the ledger saw (a reopen is always possible); a merged PR whose final blob for that path the
site's usable main does not have yet. When the ledger is unsure, the site reads UNKNOWN (`pr_ledger_unknown`: the
site defers), never "no open PR".

**One release rule, applied by the site.** The sender never turns a hold into "free" because of a PR's state, a
timeout, an ancestry read or its idea of the site's main. A row the sender marks `merged` reads free only when the
site's own usable main has that path at the row's `blob` (or lacks the path, when `blob` is null), checked by the site
at every read (section 6). Every other hold stays until the PR's own record changes (a push, a re-add) or an operator
releases a closed PR (section 8).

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

Changes nothing. Answer 200 (section 4). `probe` must be `true`.

### 2.2 Invalidate

```json
{"invalidate": true, "reason": "catch-up-unproven"}
```

`reason` matches `^[a-z][a-z0-9-]{0,39}$` (for the site's log). In one transaction: `seeded = false` and
`next_part = null` (the generation in flight, if any, is dead: its later chunks get 409 `out_of_order`). `gen`,
`done_gen`, `through` and the rows are kept. From then on the reader reads UNKNOWN until the final chunk of a later
**seed** generation (a complete publication) sets `seeded` again; deltas get 409 `seed_required`. Idempotent. Answer
200 (section 4), which must show `seeded: false`.

The sender invalidates whenever it cannot publish what it has: no complete sweep from 040's `from_sweep` on (so also
right after the 040 upgrade), no catch-up committed after the last complete sweep, a live PR whose paths are not all
known (`hidden`: a PR-level reason, or a PR the last complete sweep did not list and that has not been read by number
since), or any failed step of the cycle (`catch-up-unproven`, `step-failed`, `budget`, `throttled`). It posts one
invalidate and then nothing until it can put a seed.

### 2.3 Chunk

One put is one **generation** (`gen`) of 1..n **chunks** (`part` 0..parts-1), sent in order, one request each.

```json
{"gen": 1766102400123, "part": 0, "parts": 3, "seed": true, "base_gen": null, "final": false,
 "through_at": null,
 "rows": [{"path": "proofs/x.lean", "filing_at": "2026-12-01T10:00:00.000Z", "pr": 123, "merged": false, "blob": null},
          {"path": "proofs/m.lean", "filing_at": "2026-12-02T09:00:00.000Z", "pr": 124, "merged": true,
           "blob": "0123456789abcdef0123456789abcdef01234567"},
          {"path": "proofs/y.lean", "filing_at": null, "pr": null, "merged": false, "blob": null}]}
```

| Field | Type | Rule |
|---|---|---|
| `gen` | integer, 1..2^53-1 | Part 0 must have `gen` greater than the site's `gen`. The sender uses max(site gen + 1, now in ms). |
| `part`, `parts` | integers | 0 <= `part` < `parts`. `parts` is fixed by part 0. |
| `seed` | boolean | Same on every chunk of a gen. `true`: every path the sender ever recorded (null rows for paths no live PR has). `false`: a delta. |
| `base_gen` | integer or null | Seeds: `null`. Deltas: the site's `doneGen` the delta builds on. Same on every chunk. |
| `final` | boolean | Must equal (`part == parts - 1`). |
| `through_at` | ISO 8601 UTC (ms) or null | Final chunk: the claim (section 9), required, at most now + 5 min. Non-final chunk: must be `null`. |
| `rows` | array, at most 2,000 | Each path once (section 2.4). |

### 2.4 Row

Exactly the five keys `path`, `filing_at`, `pr`, `merged`, `blob`.

| Key | Type | Rule |
|---|---|---|
| `path` | string | `^(proofs\|statements\|reductions)/[A-Za-z0-9_.'-]+\.lean$` |
| `filing_at` | ISO ms or null | The earliest filing among the PRs that hold the path; null: none holds it. |
| `pr` | integer > 0 or null | That PR. Set exactly when `filing_at` is set. |
| `merged` | boolean | `true` only when every PR holding the path is merged (it then needs `filing_at`). |
| `blob` | 40 lowercase hex or null | Only when `merged`: the git blob id of the path at the merge commit of the latest of those merges (their final blob, read after the merge); `null` with `merged`: that merge deleted the path. Must be null when `merged` is false. |

## 3. What the site does with a chunk

Site state (one row): `through`, `seeded`, `gen`, `done_gen`, `next_part` (null: no generation open), `gen_seed`,
`gen_parts`, `gen_base`. Each request is handled in **one D1 transaction**, after OIDC verification. On any 400 or 409
nothing changes: no row, no state.

1. **400** (malformed) when: a field is missing or unknown (request or row); a type is wrong; `part` is out of range;
   `final` != (`part == parts - 1`); `through_at` is missing or unparsable on the final chunk, non-null on a non-final
   one, or more than 5 min ahead of the site's clock; `base_gen` is set on a seed or missing on a delta; a row breaks
   section 2.4 (path shape, a path twice, `filing_at`/`pr` not both set or both null, `merged` without a filing,
   `blob` without `merged` or not 40 hex); more than 2,000 rows.
2. **409** (order), body `{"error": "<code>"}`, checked in this order:
   - `part == 0`:
     - `gen <= state.gen` [`stale_gen`];
     - delta and `state.seeded == false` [`seed_required`] (never seeded, or invalidated);
     - delta and `state.gen != state.done_gen` [`gen_in_flight`] (r9: **a delta never takes over an incomplete
       generation**; only a seed does);
     - delta and `base_gen != state.done_gen` [`base_gen`].
   - `part > 0`: `state.next_part` is null, or any of `gen != state.gen`, `part != state.next_part`,
     `seed != state.gen_seed`, `parts != state.gen_parts`, `base_gen != state.gen_base` [`out_of_order`].
3. If `part == 0`: `state.gen = gen`, `gen_seed = seed`, `gen_parts = parts`, `gen_base = base_gen`. Then
   `state.next_part = part + 1`.
4. Upsert every row: it replaces that path's `filing_at`, `pr`, `merged` and `blob`. `applied = rows.length`.
5. If `final`: `done_gen = gen`; `next_part = null`; a seed sets `seeded = true` and `through = through_at` (its own
   claim, even when older than the previous one: a store reset is published as it is); a delta sets
   `through = max(through, through_at)`.
6. Answer 200 (section 4).

## 4. Answer (every 200: probe, invalidate or chunk)

```json
{"ok": true, "contract": 9, "applied": 1, "throughAt": "2026-12-18T21:58:00.000Z", "seeded": true,
 "gen": 1766102400123, "doneGen": 1766102400123, "mainSha": "0123456789abcdef0123456789abcdef01234567"}
```

Every key is required (`mainSha` too: explicit `null`).

| Field | Type | Meaning |
|---|---|---|
| `contract` | integer | `9`. Anything else: the sender puts nothing (ALERT). |
| `applied` | integer | Rows written by this request (0 for a probe or an invalidate). |
| `throughAt` | ISO ms or null | `through` (null while unset). |
| `seeded` | boolean | A seed's final chunk applied since the last invalidate. |
| `gen` | integer >= 0 | The last generation whose part 0 was applied (0: none). |
| `doneGen` | integer, 0 <= doneGen <= gen | The last generation whose final chunk was applied. `gen > doneGen`: one in flight. |
| `mainSha` | 40 hex or null | The site's main commit **when usable** (section 7); `null` when the site has no usable main. The sender only logs it (ALERT when null: merged paths stay held). |

The sender treats a missing or malformed field as no answer (`busy`: re-probe, seed next cycle). It checks that a
chunk's answer shows `applied == rows`, `gen` = its gen, `doneGen` = its gen after the final chunk (the previous
`doneGen` before it) and `seeded` after the final chunk; otherwise `partial` (seed next).

## 5. Other status codes, and what the sender does

401/403 (OIDC), 404 (the action is off: the sender stops putting for the run, recording goes on), 413 (body too
large), 429/5xx (transient). The sender: 400/401/403/413 stop its puts for the run (ALERT); 409 re-probes and
seeds; 429/5xx/no answer re-probe and seed next cycle (a chunk may have landed unanswered).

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
earlier).

## 7. The site's usable main

The site keeps its view of main (main_state / main_sync): a commit `main_sha`, the git blob id of every
`proofs|statements|reductions` path in it, and `main_observed_at`, the last time the site confirmed that `main_sha`
was GitHub's main head. The main is **usable** while now - `main_observed_at` <= **30 min** (`MAIN_USABLE`,
`tools/pr_ledger.py`). Not usable: the reader reads UNKNOWN (section 6) and answers carry `mainSha: null`.

Why 30 min: a usable main contains every merge older than about 30 min; the sender's first catch-up after a store
reset lists merged PRs back to 60 min (`MERGE_LOOKBACK` >= `MAIN_USABLE` + 2 x 120 s), and later catch-ups record
every merge after that. So a merge the usable main may lack is always in the rows (as `merged`), held until the site
has it. A site that cannot compare blob ids must treat every `merged` row as a filing (safe; merged paths then stay
held).

## 8. Operator release (closed PRs)

The ledger never releases a closed PR (a reopen is always possible). An operator who decides a closed PR will not be
reopened (a spam PR, a PR over GitHub's file cap that hides its paths) may release it in the store:

```sql
UPDATE merger_handoff.pr_ingest_gone g SET released_at = now() FROM merger_handoff.pr_ingest_pr r
WHERE g.pr = <N> AND r.pr = g.pr AND r.observed_at = g.observed_at AND g.state = 'CLOSED';
```

The next seed (or a delta naming the PR) puts its paths without it. A release is tied to the PR's current
observation: if the PR is reopened, the catch-up records it again and the release no longer applies.

## 9. What the sender guarantees (r9)

- **One sender**: the `pr-ingest` concurrency group and a file lock.
- **The claim** (`through_at` of a final chunk) is min(store watermark, now - 120 s), floored to the ms. Every
  (PR, path) association that existed at or before it is in the gen's rows or already on the site. The store's
  watermark only moves by a complete sweep (`scan_started` - 120 s) or a catch-up that settled (a single-request
  pass) and read every listed PR by number; a PR a by-number read cannot return fails the catch-up.
- **Filing times**: a PR's createdAt for the paths of its first observation, except that a PR never listed before is
  not filed before the store's watermark once that watermark is publishable (a retarget or reopen began after it); a
  path new to a PR seen with a complete list, or back after a complete list did not show it, is filed at
  greatest(createdAt, that listing's request time - 120 s, the publishable watermark). Never later than the push,
  never earlier than a time the ledger already claimed.
- **Holds**: open PRs; closed PRs the ledger saw (never released except section 8); PRs open into another branch;
  merged PRs, recorded with their final list and blob ids read after the merge (released by the site, section 6).
- **Seeds**: the first put of a run, after any invalidate, after a complete sweep (which itself waits for a catch-up
  begun after it), after any store write that raised, after a 409, 429/5xx/no answer, a partial answer, or whenever
  the site's state shows a generation in flight or a `through` ahead of the store's claim. Otherwise a delta (the
  paths of the PRs re-recorded since the last put) with `base_gen` = the site's `doneGen`.

## 10. What the receiver must implement (vs shadow-accept r2 C3b a29ee11 and the r8 contract)

1. **Probe** `{"probe": true}`: non-mutating, answers the state. (a29ee11 answered 400.)
2. **Invalidate** `{"invalidate": true, "reason": ...}` (section 2.2): `seeded = false`, `next_part = null`. New.
3. **Non-final chunks** carry `through_at: null`; 400 a non-null one. (a29ee11 400ed the null.)
4. **`base_gen`**: stored with part 0, enforced on later chunks; 409 `base_gen`. (a29ee11 ignored it.)
5. **`done_gen`** state and `doneGen` answer field; `parts` stored with part 0. Schema: a migration that ALTERs the
   existing table (a `CREATE TABLE IF NOT EXISTS` does not upgrade an existing one).
6. **409 `gen_in_flight`**: delta part 0 requires `gen == done_gen`, checked inside the write transaction. New in r9.
7. **Seed final** sets `through = through_at` (not max); delta final keeps max. New in r9.
8. **Rows** carry `merged` and `blob` (section 2.4); store them. New in r9.
9. **Reader**: unknown unless `seeded`, `gen == done_gen`, fresh `through`, `received_at <= through` and a usable
   main; a `merged` row reads free only on the usable main's matching blob. (a29ee11 lacked the `gen != done_gen` gate.)
10. **Usable main** (section 7): `main_observed_at`, 30 min; `mainSha` explicit `null` when not usable.
11. **Unknown or missing fields** are a 400, in requests and rows. (a29ee11 accepted unknown fields.)
12. **Answer** carries `contract: 9` and every key of section 4.

## 11. Test vectors (expected answers; `FakeSite` in `tests/test_pr_ledger.py` passes all of them)

Start: empty state (`gen 0`, `doneGen 0`, `seeded false`), usable main without `proofs/a.lean`. Times are 2026-12-18
UTC; R = a row `{"path": "proofs/a.lean", "filing_at": "...T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}`.

| # | Request | Expected |
|---|---|---|
| 1 | `{"probe": true}` | 200, `seeded false`, `gen 0`, `doneGen 0`, `contract 9`, `mainSha` (usable) |
| 2 | `{"probe": true, "x": 1}` | 400 |
| 3 | delta gen 1 part 0/1 base 0 | 409 `seed_required` |
| 4 | seed gen 1 part 0/1 `through_at` 11:40, rows [R] | 200, `doneGen 1`; read(a) = R's filing |
| 5 | seed gen 10 part 0/2, `through_at` null, rows [R with filing null] | 200, `gen 10`, `doneGen 1`; read = UNKNOWN |
| 6 | delta gen 11 part 0/1 base 1, `through_at` 11:41, rows [] | **409 `gen_in_flight`**; read = UNKNOWN |
| 7 | seed gen 10 part 1/2 with `through_at` set | 400 |
| 8 | seed gen 12 part 0/1 `through_at` 11:42, rows [R] | 200, `doneGen 12`; read(a) = R's filing |
| 9 | `{"invalidate": true, "reason": "hidden"}` | 200, `seeded false`; read = UNKNOWN |
| 10 | delta gen 13 part 0/1 base 12 | 409 `seed_required` |
| 11 | seed gen 13 with a row `merged: true, blob: B` for a | 200; read(a) = filing while main lacks a at B; free once main has a at B |
| 12 | (main not confirmed for 31 min) | read = UNKNOWN; answers carry `mainSha: null` |
| 13 | a row with `blob` but `merged: false`, or an extra key | 400 |
