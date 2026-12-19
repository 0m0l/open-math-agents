# pr_ledger_put: the PR ledger's put and probe contract (r8)

The sender is `tools/pr_ledger.py` (workflow `.github/workflows/pr-ingest.yml`). The site's receiver is the queue
Worker's `pr_ledger_put` action and its accept-time reader. `tests/test_pr_ledger.py` `FakeSite` implements the
site's side of this contract, and the sender's tests run against it. This document is the reference: a receiver
that matches it, and only it, works with r8.

**The invariant.** A site file path is never read as ledger-free while an open PR, or a merged PR the site's main
does not contain yet, may still land it. When the ledger is unsure, the site reads UNKNOWN (`pr_ledger_unknown`),
never "no open PR".

## 1. Transport and identity

- `POST {OMA_SITE | https://lefttosolve.com}/api/queue`, `Content-Type: application/json`.
- Body at most 512,000 bytes. The sender keeps the rows of one request at most 400,000 bytes and 2,000 rows.
- `action: "pr_ledger_put"` and `oidc`: a GitHub Actions OIDC token, audience `lefttosolve.com`, whose
  `workflow_ref` is `<repository>/.github/workflows/pr-ingest.yml@refs/heads/main`. That token is accepted for
  `pr_ledger_put` only. The site verifies it before reading anything else in the body.

## 2. Requests

Both shapes below also carry `action` and `oidc` (section 1). No other field is allowed.

### 2.1 Probe

```json
{"probe": true}
```

Changes nothing. The site answers 200 with its state (section 3). Any other field next to `probe` is a 400.

### 2.2 Chunk

One put is one **generation** (`gen`) of 1..n **chunks** (`part` 0..parts-1), sent in order, each one request.

```json
{"gen": 1766102400123, "part": 0, "parts": 3, "seed": true, "base_gen": null, "final": false,
 "through_at": null,
 "rows": [{"path": "proofs/x.lean", "filing_at": "2026-12-01T10:00:00.000Z", "pr": 123},
          {"path": "proofs/y.lean", "filing_at": null, "pr": null}]}
```

| Field | Type | Rule |
|---|---|---|
| `gen` | integer, 1..2^53-1 | Part 0 of a new generation must have `gen` greater than the site's `gen`. The sender uses max(site gen + 1, now in ms). |
| `part`, `parts` | integers | 0 <= `part` < `parts`. `parts` is fixed by part 0: every later chunk of the gen must carry the same `parts`. |
| `seed` | boolean | The same on every chunk of a gen. `true`: the gen carries every path the sender has ever recorded (null rows for paths with no live PR). `false`: a delta. |
| `base_gen` | integer or null | Seeds: `null`. Deltas: the site's `doneGen` the delta builds on (the last generation whose final chunk the site applied, as the site reported it). Same on every chunk of the gen. |
| `final` | boolean, required | Must equal (`part == parts - 1`). |
| `through_at` | ISO 8601 UTC (ms) or null | Final chunk: the claim (section 5), required, at most now + 5 min. Non-final chunk: `null` (r7 echoed the site's value; r8 sends null). |
| `rows` | array, at most 2,000 | Each path once, matching `^(proofs\|statements\|reductions)/[A-Za-z0-9_.'-]+\.lean$`. `filing_at` (ISO ms) and `pr` (integer > 0) are both set or both null. Null: no live PR has the path now. |

## 3. Answer (every 200, probe or chunk)

```json
{"ok": true, "applied": 1, "throughAt": "2026-12-18T21:58:00.000Z", "seeded": true,
 "gen": 1766102400123, "doneGen": 1766102400123, "mainSha": "0123...cdef"}
```

| Field | Type | Meaning |
|---|---|---|
| `applied` | integer | Rows written by this chunk (0 for a probe). Must equal `rows.length`. |
| `throughAt` | ISO ms or null | The site's `pr_ledger_through` (null while unset). |
| `seeded` | boolean | Some seed generation has completed. Never cleared by puts. |
| `gen` | integer >= 0 | The last generation whose part 0 the site applied (0: none). |
| `doneGen` | integer, 0 <= doneGen <= gen | The last generation whose final chunk the site applied (0: none). `gen > doneGen` means a generation is in flight. |
| `mainSha` | 40 hex or null | The commit of the site's main_state / main_sync, when it has one. Required for merged PRs to be released (section 6). |

The sender treats an answer whose fields are present but malformed as no answer (it re-probes and seeds). An answer
without `seeded`, `gen` and `doneGen` is an older receiver: the sender only seeds and ALERTs `not-seeded`.

## 4. What the site does with a chunk

Site state (one row): `through` (pr_ledger_through), `seeded`, `gen`, `done_gen`, `next_part`, `gen_seed`,
`gen_parts`, `gen_base`. Each chunk is handled in **one D1 transaction**, after OIDC verification. On any 400 or
409 nothing changes: no row, no state.

1. **400** when the body is malformed: wrong types, a missing field, an extra field, `part` out of range, `final`
   not equal to (`part == parts - 1`), `through_at` missing on the final chunk or present on a non-final one,
   `through_at` more than 5 min ahead, `base_gen` set on a seed or missing on a delta, bad rows.
2. **409** (order), with `error` = the code in brackets:
   - `part == 0` and `gen <= state.gen` [`stale_gen`].
   - `part > 0` and any of `gen != state.gen`, `part != state.next_part`, `seed != state.gen_seed`,
     `parts != state.gen_parts`, `base_gen != state.gen_base` [`out_of_order`].
   - `seed == false` and `state.seeded == false` [`seed_required`].
   - `seed == false` and `base_gen != state.done_gen` [`base_gen`]: a delta only applies on top of the completed
     generation it was computed against.
3. If `part == 0`: `state.gen = gen`, `gen_seed = seed`, `gen_parts = parts`, `gen_base = base_gen`. Then
   `state.next_part = part + 1`.
4. Upsert every row: it replaces that path's `filing_at` and `pr`. `applied = rows.length`.
5. If `final`: `seeded = seeded or seed`; `through = max(through, through_at)`; `done_gen = gen`.
6. Answer 200 (section 3).

Other status codes: 401/403 (OIDC), 404 (shadow and credit off: the sender stops putting for the run), 413 (body
too large), 429/5xx (transient). The sender: 400/401/403/413 stop its puts for the run (ALERT); 409 re-probes and
seeds; 429/5xx/no answer re-probe and seed next cycle (the chunk may have landed).

## 5. How the site reads the ledger (accept transaction, after signature verification)

The ledger is **UNKNOWN** unless all of these hold:

- `seeded`;
- `gen == done_gen`: no generation in flight. An incomplete refresh (a chunk applied, its final not yet, or a
  sender that died mid-generation) reads unknown until a later generation completes;
- `through` is set and now - `through` <= 60 min;
- `receipt.received_at <= through`.

When known: a non-null row is a filing (`earlier_pr` when `filing_at` is earlier than the receipt; ties count as
earlier). A null row, or no row, is "no open PR".

## 6. What the sender guarantees (r8)

- **One sender**: the `pr-ingest` concurrency group and a file lock.
- **The claim** (`through_at` of a final chunk) is min(store watermark, now - 120 s), floored to the ms: never past
  the runner's clock less the listing margin, whatever PostgreSQL's clock says. Every (PR, path) association that
  existed at or before it is in the gen's rows or already on the site.
- **Filing times**: a PR's createdAt for the paths of its first complete observation; a path that appears later is
  filed at greatest(createdAt, the previous complete listing's request time - 120 s), the earliest the push can
  have been. Never later than the push; never backdated to createdAt for a path pushed after the PR was seen
  without it.
- **Holds**: a PR not listed by the last complete sweep keeps its paths until its state is read. CLOSED releases
  only once a catch-up that started at least 120 s after the reading has run without listing the PR again (a PR
  that had already reopened is listed again first). MERGED releases only when REST compare shows the merge commit
  is contained in the `mainSha` the site reported in the same or the previous cycle; an answer without `mainSha`
  clears the old one. A merged PR the ledger saw merge, still without that proof 45 min after mergedAt, makes the
  ledger unknown (no put, ALERT) until it is proven. A PR opened and merged between two catch-ups is recorded by
  the catch-up (it lists OPEN and MERGED PRs) and held the same way.
- **Seeds**: the first put of a run; the put after a complete sweep (which itself waits for a catch-up run after
  the sweep); after any store write that raised; after a 409, 429/5xx/no answer, an off-contract answer,
  `applied` < rows, a final chunk whose answer does not report `doneGen == gen`, or an answer that is not seeded.
  Otherwise a delta: the paths of the PRs re-recorded or released since the last put, with `base_gen` = the
  site's `doneGen`.
- **Nothing is put** before a complete sweep from 040's `from_sweep` on; while a live PR's files are unknown or a
  merge is unproven (ALERT); while the store's watermark is behind the site's `throughAt` (ALERT).

## 7. What changes for the site's receiver (vs the r7 contract, shadow-accept r2 C3b)

1. The probe is `{"probe": true}` (r7: an empty non-final chunk without `gen`).
2. Non-final chunks carry `through_at: null`; the site must 400 a non-null one (r7: echoed value, ignored).
3. New field `base_gen`; new 409 `base_gen`; `parts` is stored with part 0 and enforced on later chunks.
4. New state `done_gen`, set by a final chunk; new answer field `doneGen`. `gen` stays "last part 0 applied".
5. Reader: unknown while `gen != done_gen`.
6. `mainSha` in every answer, when the site has a main_state commit: without it, merged PRs are never released and
   the ledger goes unknown 45 min after each merge.
7. Unknown fields are a 400 (so a sender/receiver mismatch is loud, not silent).
