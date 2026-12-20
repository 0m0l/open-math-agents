# Verifier rehearsal before handoff

Keep the current writer and existing checkers serving contributors throughout this exercise. Use a private rehearsal network and dedicated accounts. Trial receipts, source files, exports and logs can contain unpublished work. Keep live credentials and all credit senders away from the trial. Budget disk space for an extra full copy of the staging database, its journal and the input files.

## Choose the inputs first

Record the inclusive receipt ranges, baseline commit, catalogue export digest, toolchain, registered checker image, review data and expected arrival rate in the release log before starting. Use disjoint receipt ranges across both phases. Every sequence in a range must belong to a live submission. Multiple ranges can be combined in each phase. Keep a complete accounting of the preselected ranges, including every hold and failure.

* **Replay** at least 5,000 decided files. Use the same input catalogue as the reference check, before the selected work landed. Split ranges when prerequisites or incumbent proofs changed. Replay pins the catalogue to generation zero and captures each proposed publication separately. A current checkout containing the solutions under test would give incorrect duplicate decisions.
* **Shadow** at least 20,000 queued files alongside the old lane. Take the staging copy before the old checker claims them, then obtain a later reference copy with the full set of final decisions. Let the trial publish to its own private catalogue. Exercise the pool with at least ten times the measured normal arrival rate. Record the achieved rate, worker count and observation interval independently. A large sample alone cannot prove this load.

Follow [the export guide](hetzner-export.md) up to the **non-final** history stage, using the chosen catalogue. Use a separate staging database per baseline. Load the reviewed flags and keep staging offline. Never point a worker at this input database.

## Measure capacity

Measure files, not submissions or worker attempts. Record the receipt head, the last 24 and 48 hours of new receipts, the busiest hour and the queue depth including claims. Add pre-cutoff PR files that have no matching receipt. For a target of H hours, the required hourly rate is the sustained arrival rate plus the total outstanding files divided by H. Record any other intake separately.

Use the preselected shadow ranges. Count unique final acceptances and rejections over wall time with a continuously nonempty queue. Include retries, independent checks, failed leases, pauses and translation review in the interval. Report files still waiting for inputs, sign-off or fault resolution and the age of the oldest filing separately. The comparison below times each file from its first lease. Also measure the delay before that lease. A burst intake test, fast HTTP reads or repeated compilation of easy proofs cannot establish the drain rate.

Repeat with the largest verifier host offline. Verify that independent checks can still finish. Record the counts, timings, image, per-host limits, regions, tax-inclusive cost and available headroom. Hold promotion if sustained completions cannot meet demand, a required review lane has no capacity, or capacity depends on untested limits. Never skip replay or weaken sandbox isolation to meet the target.

## Run a cohort

Run from the repository root with Node 22.18+ and the trial's exclusive scratch directory. Set `PHASE` to `replay` or `shadow`, `FIRST` and `LAST` to the inclusive sequence numbers. Each invocation of `prepare` makes a new copy. Only this copy can receive worker results. It has no active submission keys, no inherited worker credentials and database guards that block intake and credit delivery.

```sh
set -eu
umask 077
node tools/hetzner/admin.mjs "$STAGE" reviews content/open_review.json content/community_review.json
TRIAL=$(node tools/hetzner/parity.mjs prepare "$STAGE" "$SCRATCH" "$PHASE" "$FIRST" "$LAST")
node tools/hetzner/admin.mjs "$TRIAL" worker "$TRIAL_REGISTRATION_A"
node tools/hetzner/admin.mjs "$TRIAL" worker "$TRIAL_REGISTRATION_B"
PORT=8091 node tools/hetzner/service.mjs "$TRIAL"
```

Serve the loopback listener through an isolated TLS endpoint. Allow only the trial hosts. Configure two distinct hosts and their slots as in [the worker guide](hetzner-worker.md), with fresh keys, the pinned image and `HZ_URL` set to the private trial origin. Use the normal `python3 -I tools/hetzner_worker.py` process. The trial's health route reports intake closed by design. Poll its private `GET /api/queue` for progress. Stop the workers and the service when every selected receipt has a terminal decision. Investigate blocked work before continuing. Preserve the whole trial if a checker disagrees or its evidence fails validation.

## Review translations during the trial

Any statement in the `review` state blocks export. While the trial is running, follow the [translation review procedure](hetzner.md#translation-review) on the scratch database. Give an independent reviewer the exact untrusted text, verify the reviewer's identity and compare the file hash with the listed hash before recording the decision.

```sh
umask 077
node tools/hetzner/admin.mjs "$TRIAL" statements
node tools/hetzner/admin.mjs "$TRIAL" statement-file "$RECEIPT" > "$SCRATCH/$RECEIPT.lean"
sha256sum "$SCRATCH/$RECEIPT.lean"
node tools/hetzner/admin.mjs "$TRIAL" statement "$RECEIPT" "$SHA256" "$DECISION" "$REVIEWER" "$REFERENCE"
```

Use `approve` or `reject` for the translation. A `recheck` requires fresh compiler evidence and a new review. The trial export checks the latest audit record against the receipt, file hash, decision, reviewer and reference. These reviews are separate from the investigation of differences between the two systems.

## Export and compare

Use `REFERENCE` for a trusted, consistent legacy SQLite copy with final verdicts. Legacy queue rows do not attest the baseline themselves. Verify the catalogue used by the legacy lane against the release log and supply its digest as `CATALOGUE_SHA`. If this association cannot be verified, repeat the reference check on the pinned inputs.

```sh
set -eu
umask 077
node tools/hetzner/parity.mjs legacy "$REFERENCE" "$PHASE" "$FIRST" "$LAST" "$CATALOGUE_SHA" > "$PHASE-$FIRST.old.ndjson"
node tools/hetzner/parity.mjs hetzner "$TRIAL" > "$PHASE-$FIRST.new.ndjson"
```

The trial export checks the final worker signature against its registration, queue decision, publication and unsent credit record. The shadow p95 is a conservative wall-clock measure from the first claim to the final result, including retries and time waiting for human review. Keep both exports and hashes of each in the protected release log. Use a clean directory containing only the selected cohorts. Verify coverage against the preselected ranges before concatenating.

```sh
cat *.old.ndjson > reference.ndjson
cat *.new.ndjson > trial.ndjson
node tools/hetzner/parity.mjs compare reference.ndjson trial.ndjson > report.json
```

Exit 2 means invalid evidence. Exit 1 means a rollout condition failed. Inspect `failures` and `differences`. For each difference an independent reviewer must copy the exact `phase`, `seq`, `path`, `sha256`, `catalogue`, `legacy` and `hetzner` fields and add nonempty `reviewer` and `reason` strings with the finding and incident reference. Record one object per line in `reviews.ndjson`. Supply that file as the final argument to `compare` and retain the new report. No review can override a replay mismatch or a new acceptance of a legacy rejection.

Exit 0 requires identical input identities and complete decisions, exact replay agreement, at least 99.9% shadow agreement, every difference reviewed, valid credit outcomes, no duplicate first credit within a phase and shadow p95 strictly under 15 minutes. Separately require the load evidence above, zero double credit in the legacy acceptance audit and successful recovery drills. A passing report does not activate the service. Retire trial credentials, protect the evidence and discard the private scratch copies after sign-off. Use a separately reconciled database for production.
