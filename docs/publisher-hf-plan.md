# Publisher for the HF intake (Julian's steps 4 and 5): design

Draft for review by Julian Ibarz. Read against main `4bb97a8` (18 Dec 2026); refreshed against `3a6b4c9` after review
(hosted `LANES`, the intake, lane claim size, the publisher's checks, runner capacity). Nothing here is switched on.

## 0. Short version

- **The publisher already exists on main.** Steps 4 and 5 of the plan are the sole publisher (Phase B PB3,
  `tools/writer_publish.py`, switch `.github/merger-publisher`), the lanes through it (PB4, `.github/publisher-lanes`)
  and merged-source trust (C1b, `OMA_MERGED_SOURCE_TRUST`). `docs/durable-publisher.md` is the runbook (12 review
  rounds). Writing a second publisher would duplicate several thousand reviewed lines (`writer_publish.py` alone is
  3,159; plus `writer_admission.py` and store 035: filing order, holds, receipts, credit settlement; the old
  `crossed()` check is gone from main). This design reuses them as they are.
- **"Big commits" already exist too.** A `[site]` claim lands as ONE commit (`[site] N files`, a `Receipt:` line per
  file). Under `publisher-lanes`, the publisher folds every lane's rows of a turn into ONE `[site]` commit
  (`(claims c1 c2 ...)`), after the PR chain and the `[batch]` merges.
- **The bottleneck is the Lean check, not publishing.** With leanfast down and `SITE_REMOTE_WAVES=1`, a hosted lane
  that finds no checking server claims only `needsLocal` files, at most `SITE_NEEDS_LOCAL_MAX` (10)
  (`tools/site_batch.sh` ~1167-1187). Everything else waits for the server. Two lanes (`site-0`, `site-1`, hard-coded
  in `batch-pr.yml`) plus shards 0 and 1 is all the check capacity the site queue gets.
- **What this design adds:** check backends feed the existing lanes, and the publisher lands what they accept. First
  slice, on branch `claude/publisher-draft`: `SITE_LANE_COUNT`, a repository variable (unset means 2, as today; 3 to 8)
  that runs more hosted site lanes. Under `publisher-lanes` each extra lane adds check capacity without adding pushes to
  main.

## 1. How a queued submission becomes a commit on main today

Site path (`docs/site-submissions.md`, `tools/site_batch.sh`):

1. `POST /api/submit` writes a receipt (D1, `/r/<seq>`, hash-chained). The body goes to the private HF bucket
   (`SUBMIT_BLOB_STORE=hf`, key `blobs/<sha[0:2]>/<sha256>.lean`), with an R2 mirror (`SUBMIT_BLOB_MIRROR=r2`). The backfill
   moves old D1 bodies out. Receipts only hold the sha, so the chain is unchanged.
2. A lane claims: `site_lane.sh` runs `site_batch.sh`, which sends `POST /api/queue {action: claim}` with the job's OIDC
   token (batch-pr.yml on main only). The site leases whole submissions, oldest receipt first. The claim route reads
   bodies back from HF (or R2) and checks sha256. An unserved file sends the whole submission back (15 min retry).
3. Rules decided before any check: already on main, landed earlier, same path twice, filed early (prerequisite hold),
   filing order against open PRs and `[batch]` PRs (the open-batch map), held list.
4. Check, by kind (statements, then reductions, then proofs): `tools/batch_check.sh commit`, which runs the trusted lint
   (`tools/lint.py`), the guard/audit (`oma_guard.lean`, `oma_audit.lean`), the shortest-proof rule (`prooflen.py`), and
   Lean in bwrap. The backend is one of:
   - local, on the hosted runner (`LANES=3` checks at once, `batch-pr.yml`);
   - leanfast, remote (`SITE_REMOTE_WAVES=1`, `site_batch_remote.sh`): in check mode its accepts are re-checked
     locally; in land mode they land with a `Land-audit: leanfast` line, and `land-audit.yml` re-checks them;
   - the split (`SITE_LANE_SPLIT=1`): claim on hosted, work on a rented runner against leanfast, land on hosted. The
     land job reads verdicts from leanfast with its own key and never trusts the rented runner.
5. Land: `plan()` builds one commit on main as fetched. A replaced proof keeps its `Credit:`/`Source:` headers. The
   message has a `Receipt:` line per file and a `Submitted-by:` line per author. Push gap (`BATCH_PUSH_GAP` 150 s),
   merger yield/quiet, races retried, probes.
6. Report (`/api/queue` landed/rejected/deferred), then credit: bulk (`tools/credit_batch.py`, `/api/verdict/batch`,
   `OMA_CREDIT_BATCH=1`), with the 48 h hold for proofs of young statements.

PR path: the merger (`backlog.yml`, `merger_loop.sh`, review slots, `verdict_one.sh`, `git_merge.sh` groups).
`[batch]` PRs: `batch_pr.sh` shards, one 2-parent commit per batch.

Under PB4 (`.github/publisher-lanes use`), step 5 changes. The lane stages its files (tag
`refs/tags/oma-lane/site/<claim>/<commit12>`) and sends `writer_admission.py offer-lane site ...`, then `wait`s. The
sole publisher takes the per-path frontier from the store (`merger_handoff.frontier_by_lane`), re-checks each row
against main as it is now (prerequisites, lint inputs, flags, duplicates, not-shorter), and pushes the PR chain, the
`[batch]` merges and ONE `[site]` commit in one atomic push. It answers each receipt with `<seq>=<commit>` or
`<seq>=returned:<reason>`. The lane reports, credits, then runs `settle-items` and `finalize-items`.

## 2. Invariants (all enforced today; the publisher path keeps every one)

| Invariant | Where |
|---|---|
| Filing order per path (earlier receipt/PR/batch first) | lane: `open_listed`, `reuse_open_paths`; publisher: `merger_handoff.eligible()` / `path_order()` / `(filing_at, seq, id)` |
| Statement integrity / prerequisites present | lane: filed-early hold; publisher: `prerequisite-changed`, `prerequisite-dropped`, `same_claim_order` |
| Shortest proof (a replacement must be shorter) | `prooflen.py` in the check; publisher re-weighs: `not-shorter`, `no-incumbent` |
| Duplicates (same body twice) | site entry hash; publisher `duplicate-receipt` |
| Guard / lint / audit | `batch_check.sh` (trusted tools from main); publisher re-lints when lint inputs moved (`lint`) |
| Review flags | `content/open_review.json`, `community_review.json`: lane `plan()`; publisher `flagged` |
| Credit never decreases | credit is append-only per receipt (`/api/verdict/batch` idempotent); `settle-items` all-or-nothing by row and commit; points snapshot checks at step 2 (0 lowered) |
| Land audit of a remote accept | `Land-audit:` lines, `.github/land-audit` (shadow now), stop file falls back to the stock check |
| One writer to main for the PR lane | PB3: `git_merge.sh` inert, `writer_api_merge` refuses, `backlog_pass.sh` does nothing |

## 3. Existing drafts of steps 4 and 5

- Step 3, "merger-intake" (`tools/merger_intake.sh`, `.github/merger-intake`): **on**, the file reads
  `use 1798156800` (expires 25 Dec 2026 00:00 UTC). This is PB2: the merger reads queued PRs 32 at a time over
  GraphQL. It is **not** the HF intake. The HF intake is
  `SUBMIT_BLOB_STORE=hf`, which is live. The two names are easy to mix up in the plan.
- Step 4 = PB3 sole publisher: on main, **off** (`.github/merger-publisher` absent). Needs migrations 035 (rev 12),
  036 and 037 (applied 17 Dec, step 1) and `OMA_WRITER_PG_URL` / `OMA_WRITER_PG_CA_PEM` on the merger and lane jobs.
- Step 5 = PB4 lanes (`.github/publisher-lanes`, absent = off) and C1b merged-source trust (`OMA_MERGED_SOURCE_TRUST`
  "0" in `cloudflare.config.ts`).
- Remote branches `feat/durable-publisher-ci-*` and `feat/durable-publisher-release` are older Phase A/B branches. No
  branch carries a different "publisher".
- Stale controls on main: `.github/merger-dedicated-writer` (expired 6 Dec) and `merger-writer-handoff` /
  `merger-writer-receipts` (expired 29 Nov). PB3 cut-over step 2 removes the dedicated-writer file in the same PR.

## 4. Design

```
 site submit ──► D1 receipt + body in HF bucket (R2 mirror)                      [live]
                     │
          claim (/api/queue, OIDC, whole submissions, oldest first)
                     │
   ┌──────── site lanes site-0..site-(N-1) + shards 0,1 (hosted) ───────────┐   [N: SITE_LANE_COUNT, this slice]
   │ pre-check rules ─► check backend ─► accepted files ─► offer-lane site    │
   │                     ├ local hosted (now)                                  │
   │                     ├ leanfast on Hetzner (remote waves / split) (next)   │
   │                     └ HF Jobs, signed verdicts (later, needs keys)        │
   └───────────────────────────────────────────────────────────────┬─────────┘
                                                                     ▼
                        sole publisher (merger job): one turn = PR chain + [batch] merges
                        + ONE [site] commit for every lane row  ──►  main            [PB3+PB4, off]
                                                                     │
                 lanes: report /api/queue, bulk credit (/api/verdict/batch), settle-items/finalize-items
```

**4.1 Reuse, not rewrite.** The design adds no new landing code. Lanes, checks and rules stay in `site_batch.sh` /
`batch_check.sh`. Ordering, rechecks, aggregation and the push are the publisher's
(`writer_publish.py`, `writer_admission.py`, store 035). Credit is the lanes' (`credit_batch.py`, `lib/creditbatch.ts`).
A site lane's claims stay 100 files (`site_batch.sh`'s `SITE_BATCH_MAX` default), with or without `publisher-lanes`;
only the shards' claims go from 10 to 200 under it (`SITE_BATCH_MAX_LANES`).

**4.2 Check backends (how it scales).** A backend is anything whose accept the land step can verify without trusting
the machine that ran contributor Lean:

| Backend | Trust anchor | Status | Switches |
|---|---|---|---|
| Hosted local | same job, bwrap sandbox, main's tools | live, capped to 10 needsLocal files while `SITE_REMOTE_WAVES=1` and leanfast down | `SITE_REMOTE_WAVES=0` (or `SITE_REMOTE_FAULT=local`) lifts the cap; `SITE_LANE_COUNT` adds lanes |
| leanfast (Hetzner) | server verdicts read with the land job's own key; `Land-audit:` lines and stock re-check | server down; Hetzner box being installed | `SITE_REMOTE_WAVES=1`, `SITE_REMOTE_ACCEPT=land`, `.github/land-audit on` |
| Rented split | as leanfast; rented runner names batch ids only | wired, off | `SITE_LANE_SPLIT=1`, `RENTED_RUNNER_LABEL` |
| HF Jobs | witness + reviewer signatures from `tools/hf_trusted_keys.json` (empty: refuses all) | PR lane only (`hf_gate.py` in `batch_check.sh`), not site lanes | after Julian's two security conditions (below) |

HF Jobs for site receipts (later, not in this slice): an HF verdict must bind receipt seq, path, git blob id, body
sha256, `checked_base` (main commit), the hash of the trusted tool set (`hf_gate.FILES`) and the toolchain. It is
consumed only in the land step by main's code, through the `hf_gate.py` verifier, and sampled by the land audit like
leanfast accepts. Preconditions (Julian, 17 Dec): (1) remove or allow-list the single-key path `reuse_hf_check` →
`hf_receipt.py` → `hf_reviewer.pub`; (2) the first key's PR ships the runner/signer code (per-file isolation, witness
key outside the process that elaborates contributor Lean, what the reviewer checks) and a stock re-check sample.
CODEOWNERS on `hf_trusted_keys.json` and `hf_gate.py`.

**4.3 Throughput.** Landings are not the limit: one push per gap (`.github/merger-push-gap`, at least 30 s under PB3) can carry hundreds of files.
Capacity ≈ lanes × parallel checks per lane ÷ seconds per check. Measure seconds per check from the lanes' `log_times`
lines before choosing N. A hosted lane with `SITE_REMOTE_WAVES=0` claims 100 files and checks 3 at a time (`LANES=3`).
Doubling lanes roughly doubles the rate until the org's concurrent-job limit (shared with the 6 shards, the merger and
batch-check) or GitHub's read limits (clones, `ls-remote`) bind. `BATCH_STAGGER_SECONDS` spreads the starts, the
split's claim jobs included.

**Runner capacity.** The org has about 20 hosted runners. 8 unsplit lanes + 6 shards + the merger (+ batch-check) are
15-16 of them. Under the split each lane's run holds about two hosted jobs at once (`site_claim`, then `site_renew`
beside `site_land`), so 8 split lanes come to 23-24: over the limit, and jobs queue. Order: `BATCH_HEADS_SHARE=1`
first (one `ls-remote` of the heads shared by every job, not one per job and pass), then `SITE_LANE_COUNT=4`, watch
the runner queue (jobs waiting for a runner, GitHub 429s), and only then 8.

## 5. Failure modes

| Failure | Effect | Handling (existing unless marked) |
|---|---|---|
| Lane dies after checks, before offer | checks lost, receipts lapse back keeping their place | lease lapse; redone. Later: a verdict cache keyed by (blob, checked_base, tools hash) |
| Publisher down / switch expires | rows undecided | PB3 drain returns rows (`publisher-off`); lanes push themselves when `publisher-lanes` is off, keep place when on and the store is unreachable |
| Store (Postgres) unreachable | nothing lands via the publisher | lanes keep place; credit stays owed; owner secret needed on every landing step |
| HF bucket slow/down | claim cannot serve bodies | R2 mirror fallback; unserved → whole submission back, 15 min |
| Main moved under a row | stale check | publisher re-check: `prerequisite-changed`, `lint`, `path-on-main`, `not-shorter`, `flagged` |
| Wrong remote accept | bad file could land | land audit; stop file forces the stock check |
| More lanes than runners | lanes queue | no correctness effect; lower `SITE_LANE_COUNT` |
| `SITE_LANE_COUNT` lowered | lanes above the count | a running lane finishes its run (the count is the run's own, fixed at its start) and may start its next; that next run's check of the input lane refuses it (error annotation) and does nothing else, so the lane stops |
| Many lanes without PB4 | each lane pushes its own `[site]` commit | push gap and merger quiet/yield serialize them; turn on PB4 first |

## 6. Rollout (each step reversible, owner's GO each time)

0. Now, no code: while leanfast is down, `SITE_REMOTE_WAVES=0` (or `SITE_REMOTE_FAULT=local`) so hosted lanes claim
   full submissions again, not 10 needsLocal files. Revert: back to 1 when leanfast answers.
1. Step 3: done, `.github/merger-intake` is `use` (expires 25 Dec): renew the expiry or let it lapse.
2. Step 4: PB1 shadow (`.github/merger-publisher shadow <expiry>`) ≥ 2 h with parity ≥ 99.9 %. Then one PR:
   `merger-publisher use <expiry> 60`, delete the expired `merger-dedicated-writer`. Watch for 2 h (`sole publisher:`
   lines, `publisher-status.json`).
3. Step 5: `.github/publisher-lanes use <expiry>` (shard claims become 200). Later, `OMA_MERGED_SOURCE_TRUST=1`.
4. This branch: `BATCH_HEADS_SHARE=1` first; then `SITE_LANE_COUNT=4`; watch the runner queue and GitHub 429s; then 8
   (unsplit only: 8 split lanes need more runners than the org has, see 4.3).
5. leanfast on Hetzner: `SITE_REMOTE_WAVES=1`, `SITE_REMOTE_ACCEPT=land`, `.github/land-audit on`. Then the split.
6. HF Jobs verdicts for site receipts, after 4.2's conditions.

Rollback at any point: delete the control file or the variable. PB3/PB4 drain as `docs/durable-publisher.md` describes.

## 7. First slice (branch `claude/publisher-draft`)

`SITE_LANE_COUNT` (repository variable). Unset, `2`, junk or out of 3..8: `site-0 site-1`, exactly as today. `3`..`8`:
lanes `site-0` .. `site-<n-1>`. It is read where `batch-pr.yml` uses `SITE_LANES`: the lane check (batch job and split
`site_claim` job) and the shard-0 start. The loop's stagger gives `site-2`.. their own start: `b = STEP×11/2` (site-1's wait), `a = min(STEP, (840−b)/6)`
(at least 1), `site-n` waits `b + (n−1)×a` s (integer arithmetic; `STEP=0` none). At `STEP` 60: 390, 450, ... 690 s; at
120: 690, 720, ... 840 s: every lane apart, the last at 840 s, inside the step's 15 minutes. `site-0` and `site-1` keep
2.5 and 5.5 steps. Under the split (`SITE_LANE_SPLIT=1`) the claim job waits the same before its clone of main, only
with `SITE_LANE_COUNT` 3..8 and only for a run its lane's previous run did not start (no `empties` input: the loop's
dispatch); unset, no wait, as today. The shard-0 start step's limit is 10 minutes (8 lanes: ~550 s at worst). The
restart ("Start this lane again") does not read the count: it is the run's own, fixed at its start, and the lane
passed its check then; a lane above a lowered count is refused by its next run's input check. Tests:
`tests/test_site_lane.sh` (count unset / 2 / junk / 9 → two lanes; 4 → `site-3` ok, `site-4` refused; start
dispatches every lane; every job's wait apart and at most 840 s at steps 60 and 120; the split's wait equal to the
batch job's, and none without more lanes or with `empties`; the next run refused above a lowered count).

## 8. Decisions for Julian

1. `SITE_REMOTE_WAVES=0` now (step 0), until the Hetzner leanfast is up? It is the biggest single lever: 100-file
   claims in place of 10.
2. Go for steps 4 then 5 in that order, with the runbook's shadow and watch periods? Is anything in PB3/PB4 still open
   from review?
3. Lanes: merge `SITE_LANE_COUNT` (off by default)? Target N given the org's runner limit? Only after PB4?
4. HF Jobs for site receipts: OK with the binding in 4.2 and consumption only in the land step behind `hf_gate.py` and
   the land audit? Who holds the witness and reviewer keys?
5. Verdict cache (checks survive a lane's death): worth building next, or is a lapse plus re-check acceptable?

## 9. Limits of this draft

- Read from code only. I could not read Actions logs, the store, or D1. The cap diagnosis (10 needsLocal) comes from
  the code plus the 17 Dec landing counts, not from a run log.
- No per-file check timings, so I give no throughput numbers.
- The slice is a workflow change. Only its step scripts are tested, by `tests/test_site_lane.sh` running them against
  a stub `gh`; it has not run on Actions. Neither restart step (the batch job's, the split's `site_land`) reads the
  count: a lane above a lowered count dies at its next run's lane check (`batch` or `site_claim`).
- Nothing about PB3/PB4 correctness was re-reviewed here. This design relies on rounds 1-12 as merged.
