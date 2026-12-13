# Reconciling normalized lengths offline

## What the index establishes

The trusted batch checkout's tools/main_sync.py reads regular submission blobs from Git. For proofs it decodes UTF-8 with replacement and universal newlines, then measures the Unicode code points remaining after tools/prooflen.py strip. The local oma-normlen cache is keyed by calculator hash and blob. A changed calculator invalidates that cache. The wire rows and D1 main_files retain a path, blob, length, first-addition time and load generation. They lose the calculator identifier. A delta updates changed paths and may backfill nulls. Confirmation of an unchanged tip leaves old non-null lengths alone.

Only main_files rows matching main_sync.load_gen participate. A reset begins a new load and the last chunk publishes it. A delta can also change the published generation without changing load_gen. Discard results if a generation changes during review. A passing source corpus cannot identify a deployed row's producer.

## Offline check

Use an independently pinned, fully populated, trusted local clone, a trusted checkout of the calculator and a consistent standalone SQLite snapshot containing just main_sync and main_files. The operator must supply the actual snapshot time and effective consumer freshness budget. Preserve source evidence separately. Never point this check at an active database. Do not copy a live SQLite file apart from its WAL.

```sh
python3 -I tests/test_audit_main_index.py
python3 -I tools/audit_main_index.py "$SNAPSHOT" "$CLONE" "$EXPECTED_COMMIT" \
  --as-of "$SNAPSHOT_UTC" --max-age-ms "$EFFECTIVE_AGE_MS"
```

Use the independently observed upstream commit for a release check. Main hints default to 1,800,000 ms and purge offers to at most 300,000 ms. Honor stricter operator overrides. The check reads no sync cache, permits no Git transport and opens SQLite immutable and query-only. It rejects a detached journal, partial sync, stale or inconsistent timestamps, unexpected or missing active paths, wrong blob IDs, unreadable proofs, missing or different lengths and inconsistent producer evidence. Historical inactive rows are ignored. Output contains totals and the recomputation fingerprint, with no source or receipt data. Exit 2 means the check could not complete, 1 means discrepancies or unknown provenance and 0 means no such findings in this snapshot. No exit code alone authorizes release.

With today's schema every active proof has unknown producer provenance. A matching length establishes its value at the pinned commit only. A trusted offline export may include an extra main_files.norm_version column with the actual originating prooflen.py SHA-256 per row from independent producer records bound to that row, blob, length and snapshot. Do not infer this from equality, assign a default, or modify the deployed schema. Mixed recorded hashes are flagged. Unrecorded mixtures cannot be reconstructed. Archive trusted tool and runtime versions along with the snapshot digest, manifest, observed commit, generation and audit output.

## Clean rebuild rehearsal and stop conditions

1. Preserve the prior snapshot, receipts, queue order and attribution. Keep length-based early purging off during any separately authorized maintenance window. Use a fresh clone with full history and no prior length cache. Independently validate the commit and the complete first-parent addition index from tools/site_batch.sh added_index. Missing first-addition data, a shallow boundary or an unexplained difference in statement or reduction dates stops publication. The audit checks proof lengths and tree identity. It does not reconstruct historical filing dates.
2. In isolation, plan a full load using the trusted batch tool. Pass the real observation time, a fresh sync ID, a new empty output directory and the actual recorded base as the compare-and-set precondition. Do not take over a pending sync. The dash chooses full regeneration even at the same tip.

```sh
MAIN_SYNC_ADDED_INDEX="$COMPLETE_ADDITIONS" GIT_ALLOW_PROTOCOL= GIT_NO_REPLACE_OBJECTS=1 \
  python3 -I tools/main_sync.py "$CLONE" "$EXPECTED_COMMIT" - "$EMPTY_DIR" \
  "$SYNC_ID" "$OBSERVED_UTC" "$RECORDED_BASE"
```

3. Check sequential chunk numbers, one initial reset, one final publish, a single target and sync ID, complete coverage and no null proof lengths. Retain the producer hash and emitted rows as a manifest. Replay using the existing main_sync handler in an isolated database. Validate the post-load export against that manifest and Git, compare first-addition times separately, and run tests/mainindex.test.mjs for the actual transaction, retry and concurrency behavior. The Python fixture exercises generation and materialized SQLite rows. It does not emulate D1 transactions or network behavior.
4. Production application and access require separate authority. Use only the existing ordered, authenticated main_sync path. Never directly overwrite D1 rows. Abort on observation drift, conflict, failed precondition or incomplete generation. A fresh same-commit delta cannot repair stale non-null values. If an authorized load stops halfway, leave length decisions disabled, inspect sync ID and sequence, and follow the existing retry or stale takeover protocol. Reconcile again against a fresh snapshot after publication and after any restore. Never replay a previous generation over newer receipts or edit prior credit.
5. The submitted proof is measured anew by the Worker when producing a purge offer. The job fetches upstream, verifies the incumbent blob and measures it in Python. Its length confirmation echoes the offered candidate length. Scanner parity, fresh candidate validation and deployment consistency therefore matter even after index reconciliation. If uncertain, leave receipts queued for the normal claim, which reads both proofs. Do not declare a generation verified from timestamps or scanner tests alone.
