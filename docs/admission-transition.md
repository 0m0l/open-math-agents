# Frozen admission rollback rehearsal

This is a read-only reconciliation aid. It has no production binding, cannot stop a writer, cannot grant an allowance, and never approves reopening. Run only on trusted, protected standalone SQLite exports. The two exports include contributor content. Never commit or log them. Hold on any error or missing evidence.

1. Before expanding, require owner-enforced fencing of every admission, publication, credit, rejection and cleanup path. Rehearse on isolated copies. Without this ability keep the old ceiling. The site's closed switch alone also stops claims and does not close GitHub. Disabling a route can cause CLI fallback. Include outstanding fallback requests and PR revisions in the inventory.
2. On reversal stop new expanded work and fence side effects. Wait for in-flight transactions and reservations. Pin a consistent initial export, independent receipt head, outstanding PR opening and revision history, trusted policy and exception history, live and shadow status, signed identities, worker versions, rival ordering, and publication/credit evidence. Retain the original immutable backup and every intermediate checkpoint. The receipt does not name a policy. Never infer one from a submitted time. Hold on uncertain eligibility. No higher limit passes to a different file or receipt.
3. Keep all routes frozen between observations. Only if the original stack is safe and the owner can selectively control the drain may the original pinned workers process original jobs, under all normal limits. Preserve original sequence and claim history. No terminal rejection, quarantine, expiry cleanup, new filing, resubmission or new priority clock. Reconcile publication and credit through the existing authorities. Hold competing or disputed work for owner review. Any other unresolved route blocks restoration. Stop writers again for each fresh export.
4. An independent operator must authenticate and pin the following record **outside** the tool. A digest supplied alongside an untrusted export establishes nothing. Reject stale epochs and replayed records against the operator's current fence and high-water marks. Check all signatures against archived keys, actual repository order, receipts, publication blobs and ledger externally. Bind the underlying evidence by hash. Keep the hashes private. Record format is illustrated in the frozen rollback test in tests/submit.test.mjs.

| Field | Required meaning |
|---|---|
| format, phase | oma-frozen-v1 and drain or restore |
| epoch, current_epoch | Same nonzero 64-hex identifier of this uninterrupted fence, freshly confirmed |
| previous, current | SHA-256 of initial and current sealed exports, no WAL or journal |
| policy, restore_policy | Distinct SHA-256 of trusted expanded and ordinary manifests covering exact tools, effective caps, exceptions and route configuration |
| expected_workers, workers | Sorted exhaustive IDs and observed ID to policy digest map for every enabled checker including remote |
| initial_claims, current_claims | SHA-256 from the independent append-only claim journal at each checkpoint. Include every attempt and empty claim. Sort by binary claim ID then numerical sequence. Hash compact UTF-8 JSON arrays [claim ID, original registration time, receipt sequence or null for empty] each followed by LF. Reconcile this journal continuously to the authoritative claim stream. Never derive the expected digest from the export under review. Missing journal coverage blocks restoration |
| checkpoint | Pair of independent last receipt sequence and entry hash |
| inventory, current_inventory | SHA-256 of immutable claims across other routes including PR number, author, timestamps, exact heads and blobs, base, target, policy and rivals. Any change requires review |
| priority_evidence, other_pending | SHA-256 of reconciled external order, eligibility, outcomes and credits. Zero outstanding elsewhere |
| published | Map from originally outstanding, now settled receipt number to ordered triple of entry hash, Git blob and published commit verified on main |
| writers_fenced, intake_fenced, cleanup_fenced, priority_reconciled, signatures_verified, inventory_complete, capacity_safe, remote_idle | Each independently established true at observation |

Run with Python 3.11 or newer inside the incident boundary.

```sh
python3 -I tools/admission_transition.py initial.db current.db record.json "$INDEPENDENT_RECORD_SHA256"
```

HOLD or HOLD_PENDING (exit 2) keeps the fence. Pending permits no automatic action. Missing or divergent history, unresolved credit, quarantine, or rejection of pending work needs owner adjudication. This deliberately conservative check may block on unrelated or historical work. Recover missing evidence from protected backups and public checkpoints under the existing restore guard. Never overwrite newer receipts. DRAIN_RECONCILED (exit 0) allows an owner to consider installing the lower ceiling everywhere under the same fence. Check anew with phase restore, fresh inventory and worker measurements. RESTORE_RECONCILED (exit 0) still requires an atomic owner recheck of the same fence, no new intake or pending work, verified effective ceilings on each route and independent sign-off. Reopen ordinary intake only then. Monitor the first new sequence and parent hash, exact publication, priority and credit. Refreeze on any mismatch.
