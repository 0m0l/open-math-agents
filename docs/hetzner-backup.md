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

The SQLite backup API captures a consistent committed snapshot including WAL changes. Only the copy is altered. The exporter pauses intake and checking in the copy, expires leases, requeues outstanding claims, verifies SQLite integrity, receipt continuity and body digests, then atomically publishes a new compressed file. An incomplete handoff blocks the backup. A promoted writer can take a backup during an interrupted PR import before the first activation. The backup record then has a `resumePR` field. Keep the approved file and its digest on the recovery host. Verify the digest and resume that exact import on the paused copy before opening intake. Every other incomplete import blocks the backup.

Record the returned archive SHA-256, sequence number and chain hash over an independently authenticated channel. Encrypt copies for storage and transfer. Keep multiple recovery points. Monitor and retain public receipt heads independently, more frequently than full backups. A hash kept only beside its archive cannot establish authenticity. Never copy a live SQLite file on its own.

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

After reconciling all changes, rotate compromised credentials, run `verify` against the latest known head, point the supervised service at the recovered file and confirm the paused health response. The restore output includes the original `migration` checkpoint used by `intake`. Keep it distinct from the latest recovery checkpoint. The commands below resume a previously activated pool. If the restored writer had never activated, follow the [first activation checks](hetzner.md) with the verified roster and final PR inventory.

```sh
node tools/hetzner/admin.mjs "$NEW_DB" intake "$MIGRATION_SEQ" "$MIGRATION_HASH"
node tools/hetzner/admin.mjs "$NEW_DB" activate
```

Restore routing to only this instance. Verify new receipts extend the known head. Resume workers and the idempotent credit sender, monitor queue progress and take a fresh backup. Never reactivate legacy submission or GitHub merger workflows to recover a missing receipt.
