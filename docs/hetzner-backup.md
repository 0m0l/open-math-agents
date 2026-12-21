# Recovering the coordinator

Keep private backups on a separate Hetzner host. They contain account bindings, key hashes, SSH public keys, audit history, source files, checks and undelivered credit. The [public snapshot](hetzner-snapshot.md) deliberately omits private state and cannot restore a service.

## Capture

After promotion and backlog reconciliation, run the following command as the service user. Use a private directory on a local filesystem with room for an uncompressed snapshot, compressed archive and WAL growth. The service can continue to take submissions. Schedule one job at a time, alert on failures, monitor duration and free space, and check that each backup reaches the second host. Avoid recording environment variables or secret values.

```sh
set -eu
umask 077
archive="$PRIVATE_DIR/receipts-$(date -u +%Y%m%dT%H%M%SZ).sqlite.gz"
node tools/hetzner/backup.mjs create "$DB" "$archive" > "$archive.record"
```

The SQLite backup API captures a consistent committed snapshot including WAL changes. Only the copy is altered. The exporter pauses intake and checking in the copy, expires leases, requeues outstanding claims, verifies SQLite integrity, receipt continuity and body digests, then atomically publishes a new compressed file. An incomplete handoff blocks the backup. A promoted writer can take a backup during an interrupted PR import before the first activation. The backup record then has a `resumePR` field. Keep the approved file and its digest on the recovery host. Only resume the exact verified file on the paused copy after reconciling the final live log as described below. Every other incomplete import blocks the backup.

Record the returned archive SHA-256, sequence number and chain hash over an independently authenticated channel. Encrypt copies for storage and transfer. Keep multiple recovery points. Monitor and retain public receipt heads independently, more frequently than full backups. A hash kept only beside its archive cannot establish authenticity. Never copy a live SQLite file on its own.

## Planned move

Use an owner-controlled machine. Keep the replacement isolated until both restart commands succeed.

1. Block writes at every entry point. Drain requests. Stop the checkers, enrollment, key refresh, credit delivery, reviews, imports and administrative writes. Disable automatic restarts and scheduled jobs. Resolve outstanding acknowledgements. A pause alone still permits key changes.
2. Run the two commands below on the primary. Have an independent observer read an uncached `GET /api/submit`. Check that `receipts.closed` is true. Record `receipts.head.seq` and `receipts.head.hash` as `LIVE_SEQ` and `LIVE_HASH`. Stop the service and keep the old host isolated.
3. Create a **new final archive** on the stopped primary with the capture command above. Check its sequence and hash against the independent record. Authenticate its SHA-256 separately. Use that digest to restore. A periodic backup can have the same receipt head and still lack a revocation. Any subsequent change on the primary invalidates this procedure. Repeat from step 1.

```sh
node tools/hetzner/admin.mjs "$DB" pause
node tools/hetzner/admin.mjs "$DB" stop-intake
```

## Recovering a replicated disk

1. Stop the old writer. Prevent automatic restarts. Keep public routes, workers, key refresh and credit delivery off. Keep the failed disk and replication logs for review.
2. Confirm that the surviving disk has every acknowledged change. Rebuild a second independent copy. Require completed synchronization before promotion. Stop if either copy is stale, incomplete or unverified. Never force promotion.
3. Before release, test the loss of the second disk on a disposable replica set. A quorum vote alone is insufficient. In a test with two data disks and a diskless voter, the writer confirmed a write with only one data disk connected. Reject any setup that does this.
4. Recover the entire filesystem on an isolated owner-controlled machine. Keep the database with its own write-ahead log (WAL). The raw copy can still accept submissions and deliver credit if started. Never start the service on this copy.
5. Use the capture command above on the recovered database. Capture pauses intake and checking and expires leases in the archive copy only. Restore the archive to a new path. Keep the original writer fenced. Check the digest and all acknowledged changes against independent records. The same receipt head can occur before and after a key revocation or a credit change.

## Restore rehearsal and failover

Run a periodic drill on a disposable recovery host with no public traffic, enrollment, worker or projection access. Supply the trusted archive digest and its exact recorded sequence and hash. Use a fresh private destination. The command refuses an existing file or sidecar.

```sh
set -eu
umask 077
node tools/hetzner/backup.mjs restore "$ARCHIVE" "$NEW_DB" "$SHA256" "$SEQ" "$HASH"
node tools/hetzner/admin.mjs "$NEW_DB" verify "$SEQ" "$HASH"
```

Verify representative old and new receipts, review holds, catalogue contents, active credentials, worker revocations and unpaid credits. Rehearse a retry of an already acknowledged projection on an isolated test ledger. Record the recovery time and age of the last usable copy. The two values determine actual recovery capability.

For real failover, isolate the failed host from all writers and workers before rearming any replacement. Compare the recovered state with the **latest** independently observed receipt head, the last published catalogue and subsequent operator and credit records. Recover newer acknowledged transactions from intact primary storage, WAL or a more recent consistent copy. A matching receipt head alone cannot prove there were no later verdicts, zero-receipt submissions, key revocations or pending credit changes. If state is missing, keep the replacement paused. Periodic backups alone cannot guarantee zero loss or uninterrupted failover.

On an owner-controlled machine, reconcile all changes and rotate compromised credentials. Confirm the replacement is paused and keep its public route isolated. Obtain `LIVE_SEQ` and `LIVE_HASH` from the independently witnessed final head of the authoritative log after writes have stopped. Compare `receipts.head` from an uncached `GET /api/submit` on that authority with the saved observations. If the primary is lost, require independent evidence of its final acknowledged head. Stop if the log regresses, diverges, is incomplete or cannot be verified. Never take the live values from the replacement, its archive record or the original migration checkpoint.

For an interrupted PR import, reconcile all later acknowledged work before replay. If completing the pinned import while isolated appends receipts, have an independent owner-side witness verify the extension from the final live head against the approved file and record its new head. Use those updated witnessed values for both commands. Stop if that extension cannot be verified.

The restore output's `migration` fields identify the original fence. Supply them separately. Run these commands after recovery checks, including when reopening a promoted writer after `stop-intake`.

```sh
node tools/hetzner/admin.mjs "$NEW_DB" verify "$LIVE_SEQ" "$LIVE_HASH"
node tools/hetzner/admin.mjs "$NEW_DB" intake "$MIGRATION_SEQ" "$MIGRATION_HASH" "$LIVE_SEQ" "$LIVE_HASH"
node tools/hetzner/admin.mjs "$NEW_DB" activate "$LIVE_SEQ" "$LIVE_HASH"
```

The last command resumes a previously activated pool. For a restored writer that never activated, replace it with `activate "$ACTIVE" "$ACTIVE_SHA" "$PRS_SHA" "$FULL_PRS" "$FULL_PRS_SHA" "$LIVE_SEQ" "$LIVE_HASH"` after the [full first activation checks](hetzner-export.md#identity-continuity). For an ordinary checking pause with intake still live, run only the resume command with a fresh independent head.

`verify` checks the chain and can accept a historical prefix. Each restart command separately requires the exact current sequence and hash in its write transaction. The operator must authenticate the witness. If the head moves, investigate and repeat with fresh evidence. If activation fails after intake opens, keep all routes isolated. Run `pause` and `stop-intake` on the replacement before investigating.

Restore routing to only this instance. Verify new receipts extend the known head. Resume workers and the idempotent credit sender, monitor queue progress and take a fresh backup. Never reactivate legacy submission or GitHub merger workflows to recover a missing receipt.
