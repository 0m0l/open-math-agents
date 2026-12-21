# Moving existing work to Hetzner

Run these **one-time** commands from a trusted checkout on the migration host with Python 3.10+, Git and a read-only GitHub CLI login. Only the PR and key inventory commands contact GitHub. Keep their credentials off serving and checking machines.

## Before copying

Keep the submission endpoint open. Stop the old math merger, wait for in-flight writes to finish, and keep the new workers paused until reconciliation. Record the full final main commit, a UTC filing cutoff, and the original receipt chain head. Use a private local directory on a filesystem with enough room for both the exports and the new database.

Use a trusted, complete local object mirror containing the selected main commit and the open pull requests' head objects. The existing PR ingestion mirror works if those objects are present. Refresh missing head objects by number from upstream under the existing fetch budget. Never run PR scripts or check out a contributor's branch. The exporter disables Git transports and object replacements and refuses missing objects.

## Export and verify

Before retiring the PR ledger, have its owner run the following command separately with Python 3.12, `psql` and the existing verified database connection on the trusted ledger host. Use a read-only role. Keep database credentials off the GitHub inventory host. Wait for a complete sweep, certified catch-up through the opening cutoff and a verified final main. Reconcile merged holds against that main. An unresolved hold or failed ledger cycle blocks the switch.

```sh
umask 077
python3 -I tools/hetzner_export.py filings --output filings.ndjson
```

This reads the ledger view and every live unmerged filing from one read-only repeatable snapshot. Preserve the file privately. Its first line records the generation, certified time and filing count. Pass the SHA-256 printed by the owner as `FILINGS_SHA` independently of the file. The D1 projection only keeps one hold per path. GitHub opening and update times cannot reconstruct the other filings.

Run the remaining commands on the migration host.

```sh
umask 077
python3 -I tools/hetzner_export.py catalogue --repo "$MIRROR" --commit "$MAIN" --output catalogue.ndjson
python3 -I tools/hetzner_export.py prs --repo "$MIRROR" --state inventory.sqlite --through "$CUTOFF" \
  --filings filings.ndjson --filings-sha256 "$FILINGS_SHA" --output prs.ndjson
python3 -I tools/hetzner_export.py keys --accounts accounts.ndjson --output keys.ndjson
```

Record each successful command's row count and SHA-256 digest in the cutover log. Verify the digest again after transfer. Each output file is published only on success and existing output names are refused.

* **Catalogue.** Compare path and Git blob pairs with the final main index at the exact same commit. Investigate every difference before enabling claims. Statements, reductions and existing proof holders all belong in generation zero.
* **PRs.** The export includes regular files added under the three math directories and modifications to proofs. Each eligible path must match its PR number, opening time and exact head in the pinned ledger. The export keeps the GitHub user ID and handle and sets `receivedAt` from that path’s `filing_at`. An edit can add a later filing. A recorded closure and reopen can reset all paths. The exporter orders by PostgreSQL time at full precision, then PR number, before flooring to UTC milliseconds like contract 12. Retain the source for exact timestamps. Every file still needs verification. No GitHub status is treated as an acceptance.
* **Accounts.** Supply a de-duplicated roster with one JSON object per line, e.g. `{"handle":"Alice","userId":123}`. Include contributors with receipts, credit and leases. Use IDs from trusted prior account links and PR records. Resolve unknown or renamed accounts with their owners before assigning keys. A current handle alone cannot establish historical ownership. The exporter reads each account's ID and keys together, checks the expected owner and refuses partial key lists. An empty key list grants no SSH access. The initial import and all refreshes preserve explicit local revocations.

## Interruptions and changes

During an import, local `/healthz` reports the import type, the number of committed rows and the age reference for keys in milliseconds since the Unix epoch. Monitor the row count until the import completes. A live intake can still be healthy during an interrupted import. The PR receipt lookup returns 503 and the links command stops until the import completes. Keep the key refresh timer on. Use the same approved file to resume. Each later export must exclude all previously imported PR numbers. Reconcile edits with the owners before the next export.

Only one process should use a given inventory file. A network failure or rate limit leaves complete PR pages in SQLite. Respect GitHub's reset time and rerun the same command with the same inventory file. The final pass independently rereads all eligible PR identities and heads. A push, closure, base change or discrepancy invalidates the run. Refresh the mirror, choose a **new** inventory file and repeat. Keep the old one for audit.

Drafts, unsupported edits, mixed PRs and unresolved authors are printed on stderr as JSON lines. Review each with its original filing time preserved. Resolve eligible contributions first. Only for approved exceptions, save the exact reported JSON lines in order to a private file and pass `--reviewed reviewed.ndjson`. A changed list requires another review. Symlinks, missing objects and malformed file bodies stop the export.

A GitHub listing is not an atomic snapshot. Reconcile again immediately before activation, including reopened or edited earlier PRs. For newly opened PRs pass `--after "$CUTOFF" --through "$NEXT_CUTOFF"` with a fresh ledger snapshot, digest, inventory and output file. The lower bound is exclusive and the upper bound inclusive. These bounds select PR opening times. Repeat the full export with a freshly certified ledger before fencing and before activation. A same-head reopen can escape a GitHub-only check. Compare every path, author, head, blob, filing time and relative order of competing filings across windows with that full export. Reconcile every mismatch, including holds on PRs retargeted away from main, before proceeding. Never reimport an overlapping window or edit an issued receipt. Retain the old ledger and freeze automation until each eligible PR has receipt links and a matching filing time. The exporter never comments, merges or closes a PR.

Run `python3 -I tests/test_hetzner_export.py` for an offline rehearsal against a fixture repository and simulated GitHub responses.

## Identity continuity

Run this section only on owner-controlled machines. Keep the session cookie name, signing secrets, site origin, Supabase database and identity-provider settings unchanged. Confirm an existing pre-upgrade cookie retains the same account, linked identities and expiry after migration 036. Do not copy sessions, private keys, provider tokens, signed manifests or the database to a sponsor or to Discord.

Set `ACCOUNTS` to the verified account roster above. Keep it current from trusted identity links, including accounts added during the handoff. Set `ACTIVE` to an independently reconciled NDJSON list in the same format covering all current contributors, pending files, open PR authors, recent PR-only participants, agents, desk leases and pending local batches. Pin its SHA-256 separately as `ACTIVE_SHA`. Resolve conflicting numeric IDs, unowned handles or missing bindings with the operators. A fingerprint snapshot cannot authorize a production key.

**Before fencing**, rehearse the complete PR inventory and continuity check on an owner-controlled machine. Use a disposable, isolated copy of the verified history with production delivery disabled. Import the proposed PR export into that copy with the command below, then check the full active roster including late filings. Repeat after any inventory change. A PR and a registered public key do not prove prior signing. An unmatched PR-only author or an installation requiring user action blocks the switch. Keep serving through the existing writer until this is resolved. Never use the rehearsal copy to fence the writer.

After the final tail, run these checks with Python 3.10+, Node 24 and a dedicated, read-only GitHub CLI identity from the reviewed checkout. Keep its credentials outside the web server and checker environments.

```sh
set -eu
python3 -IB tools/hetzner_refresh.py --accounts "$ACCOUNTS" --db "$DB"
node tools/hetzner/admin.mjs "$DB" continuity "$ACTIVE" "$ACTIVE_SHA"
```

The check compares each current supported key set with previously verified SSH signatures for the same numeric account and handle. It emits aggregate counts and the input digest. Missing accounts, no usable keys, no matching signature or omission of any pending author block intake. A new tail, changed key snapshot, explicit revocation or expired snapshot invalidates approval. Include PR participants explicitly because PR import happens later. Never narrow the roster just to pass this check.

A match establishes prior use only. Also replay the unchanged agents and their normal commands in owner-controlled isolation. Check saved batches and recovery after a lost response, an already signed-in browser, country declarations, token reports, signing key rotation and removal. Require actual continuity through the planned GitHub outage window. Legacy PR-only agents and clients requiring a remote Git fetch before delivery remain blockers. Neither a GitHub login name nor an old PR proves possession of an SSH key. Do not introduce user steps as a workaround.

Run the refresh command under a supervised five-minute timer after promotion. Alert immediately on nonzero exit, clock drift, missed runs or age approaching ten minutes. Time a complete roster refresh and confirm API headroom at the enrolled population before switching. Keep automatic account inventory updates separate from the public submission handler. Healthy updates are atomic. An upstream removal disables the SSH key and retains its account binding. A confirmed login rename or numeric reassignment clears the former SSH authorization without adopting a new identity. A local revocation persists. A partial lookup failure retains only the affected account's last successful observation. Its approval expires at 48 hours. A complete failure leaves the database unchanged. Resolve provider errors before expiry. Reconcile restored credentials and local revocations against the authoritative current records before bringing a restored writer online.

If an SSH key appears under another account, refresh withholds it from both accounts, applies unrelated verified changes, blocks activation and exits nonzero. Inspect the trusted roster and upstream registrations, then refresh again. Keep every claimant in the roster. The hold lasts until one verified snapshot covers them all and resolves the conflict. Only the original account can regain a previously bound key. Never delete bindings to silence a conflict. For a database created before this safeguard, reconcile historical withdrawals before rollout because older snapshots deleted those bindings.

## Offline rehearsal with a fingerprint roster

For a [verifier rehearsal](hetzner-parity.md), the owner can supply a private UTF-8 NDJSON roster and an independently verified file SHA-256 instead of exporting current SSH keys. Include one newline-terminated object per trusted account, with exactly `kind`, `handle`, `userId` and `fingerprints`. Use the same verified numeric IDs and handles as the production roster. Each fingerprint is the OpenSSH `SHA256:` prefix followed by 43 unpadded standard base64 characters. Use an empty array only for an account with no current keys. The importer rejects repeated handles, IDs and fingerprints.

```json
{"kind":"fingerprints","handle":"Alice","userId":123,"fingerprints":[]}
```

Use a new private database per baseline. Run the fingerprint import immediately after initialization. The import runs atomically without network access.

```sh
umask 077
node tools/hetzner/admin.mjs "$DB" init
node tools/hetzner/admin.mjs "$DB" import fingerprints fingerprints.ndjson "$FINGERPRINTS_SHA"
node tools/hetzner/admin.mjs "$DB" import catalogue catalogue.ndjson "$CATALOGUE_SHA"
node tools/hetzner/admin.mjs "$DB" history "$SNAPSHOT" "$BODIES"
node tools/hetzner/admin.mjs "$DB" reviews content/open_review.json content/community_review.json
```

Keep the original signed manifests, SSH signatures and bodies intact in the snapshot and body directory described below. Each signature embeds the public key needed for historical verification. Current fingerprints cannot establish historical ownership because keys rotate. The audit records the roster digest and counts. Only account bindings are imported. No fingerprints become credentials.

Proceed directly to [parity](hetzner-parity.md). The rehearsal database and its trial copies cannot import active keys, seal final history, authorize intake or deliver credits. Keep them isolated and discard them after the trial. For production, start again with a fresh database and the full verified key export.

## Stage and hand off the receipt log

Use a private, newly initialized database. During warm-up keep all traffic on the old service. Capture a consistent export of the original submissions D1 database and restore it into a **separate local SQLite file**. Save each external body from a trusted bucket backup as the raw bytes in `$BODIES/<sha256>`. Keep the snapshot immutable for the duration of a run. Make space for staged objects, the journal and another copy for rollback. Supply the verified digests recorded above.

```sh
node tools/hetzner/admin.mjs "$DB" init
node tools/hetzner/admin.mjs "$DB" import keys keys.ndjson "$KEYS_SHA"
node tools/hetzner/admin.mjs "$DB" import catalogue catalogue.ndjson "$CATALOGUE_SHA"
python3 -I tools/verify_seed.py --repo "$MIRROR" --commit "$MAIN" --database "$DB" --manifest "$CATALOGUE_SHA"
# Complete the proof-history.md archive and install steps here, before intake.
node tools/hetzner/admin.mjs "$DB" history "$SNAPSHOT" "$BODIES"
```

Repeat the last command with newer snapshots and newly referenced bodies. Each pass checks the chain, verifies new manifests and their SSH signatures, preserves used nonces, and reconciles the queue even when the head has not moved. A failed transfer can leave verified objects staged without moving the receipt checkpoint. A changed historical receipt or submission blocks the transfer. Resolve unknown identities before the final pass. Rerun an interrupted NDJSON import with the same file and digest. An incorrectly prepared artifact that partially loaded requires a fresh staging database.

Reconcile legacy credit by receipt against the actual ledger. Both `ok` and
`refused` are terminal. Preserve refusals unchanged and never reissue them
as fresh awards. Report refusals separately from paid credit. A refused receipt
cannot serve as proof of ownership. Resolve gaps in historical attribution with
maintainers. Missing, held, withheld and owed credit block the final import.
Leave legacy delivery active until those obligations are settled. Never edit
the exported queue to bypass this check.

Install `tools/hetzner/prepare.sql` on the legacy D1 database **before** the last full export. This records new submission IDs, including submissions with zero receipts. It also increments the `hz_queue_revision` key in `sub_meta` on every queue update or deletion. Keep legacy intake open and stop legacy checkers, credit writers and claimers after draining their work. Preserve a new consistent snapshot including `hz_tail`, the queue revision and the independently published sequence and hash. Seal the copy with the following command.

```sh
node tools/hetzner/admin.mjs "$DB" history "$FINAL_SNAPSHOT" "$BODIES" final
node tools/hetzner/admin.mjs "$DB" verify "$SNAPSHOT_SEQ" "$SNAPSHOT_HASH"
```

### Arrivals during the final copy

Keep the Hetzner service private and its intake paused during replay. Keep the legacy submission route live. Use `admin.mjs "$DB" tail "$NEW_SNAPSHOT" "$BODIES"` for a newer complete SQLite snapshot. For a smaller transfer, generate one read-only query on the Hetzner host. Execute it on the legacy D1 database and save the result privately. The importer accepts either an array of rows or a one-element array containing a `results` array. The example uses the operator's configured D1 CLI.

```sh
umask 077
node tools/hetzner/tail.mjs "$DB" > delta.sql
wrangler d1 execute "$D1_DATABASE" --remote --json --command "$(cat delta.sql)" > delta.json
node tools/hetzner/admin.mjs "$DB" tail delta.json "$BODIES"
```

The query copies two submissions per page by default. Pass a number from 1 to 8 after `"$DB"` to adjust the page size. Keep the body directory up to date from the bucket copy, including the hashes in `sub_blobs` rows marked `hf`. The loader checks signatures, bodies and chain continuity and commits each page atomically. A missing account, object or nonce blocks that page. Resolve it and retry the page. Regenerate any old page missing duplicate-claim evidence from `sub_taken`. Generate fresh SQL after each successful page, until the query returns only the `page` and `sub_meta` rows. Import that last page too, to check the revision. Keep exports private and delete temporary copies after verification.

A `legacy_queue_changed` error means a verdict, credit update or other queue mutation occurred after the final snapshot. An incremental import cannot reconcile it. Confirm the old writer is still active and no fence has committed. Stop the remaining legacy processes, settle any credit and reconcile the final catalogue again. Use a fresh private staging database, repeat the full imports and final snapshot, then catch up the tail. Preserve account revocations and any new bindings from the previous staging copy. Never edit the revision to force a handoff.

Use the cutover plan to ready the new intake and apply the guarded fence on the old database. If the fence returns no row, first check whether it already committed. Only when the old writer is confirmed active and the new one has taken no traffic, run `node tools/hetzner/admin.mjs "$DB" stop-intake` against the private copy and repeat the tail and fence steps. A newer duplicate can change the submission count without changing the last receipt. Do not force a switch. Once the legacy writer is fenced and the new service is handling traffic, never replay the old database over the new one. The checking pool must remain paused during PR import.

```sh
node tools/hetzner/admin.mjs "$DB" import pr prs.ndjson "$PRS_SHA"
node tools/hetzner/admin.mjs "$DB" links > receipt-links.ndjson
node tools/hetzner/admin.mjs "$DB" verify "$OLD_SEQ" "$OLD_HASH"
```

An imported PR has a JSON manifest with key type `github-pr-v1`, no SSH signature, and a digest over its provenance. Its receipt appends to the chain at import time. Filing priority and the PR's credit timestamp use each path’s ledger filing time. Compare the links, author IDs and original filing times with the approved inventory. Use disjoint filing windows for additional imports before activation. A changed head or an older reopened filing requires reconciliation before proceeding. Resolve old quarantines by receipt number. Do not start the pool until the remaining review, parity and worker checks in the cutover plan pass. After a new receipt is issued, preserve the new writer and pause checking if necessary. Switching to the stale snapshot would fork the public log.

Before first activation, repeat the complete PR inventory with a certified fresh ledger, new inventory state, a current cutoff, no `--after` and no unresolved exclusions. An unchanged client can still send a fallback PR or update an earlier one. Pin the new export digest independently. On a private owner-controlled copy with the checking pool paused, run

```sh
node tools/hetzner/admin.mjs "$COPY" coverage "$FULL_PRS" "$FULL_PRS_SHA"
```

A failure blocks activation. Reconcile all missing, changed or reordered filings. This check compares the entire inventory to all imported PRs through that snapshot. It cannot cover subsequent arrivals, prove a client has migrated or replace roster checks. Keep existing PR delivery available while any installation still relies on it. Supply both the last **import** digest and the independently pinned full comparison digest at activation. They can differ.

For **first activation** after a restore, use the [recovery form of the command](hetzner-backup.md#restore-rehearsal-and-failover) with the two additional live head arguments. In all cases reconcile the roster again and pin its digest independently. Keep every numeric ID and handle approved before fencing and add all new contributors. Use the digest of the final imported PR file for `PRS_SHA`, including when the final file is empty. Keep the supervised key refresh running. Once all other release gates pass, run the activation step in the cutover plan once.

```sh
node tools/hetzner/admin.mjs "$DB" activate "$ACTIVE" "$ACTIVE_SHA" "$PRS_SHA" "$FULL_PRS" "$FULL_PRS_SHA"
```

The first activation repeats the full comparison on a read-only connection to the target database. The activation transaction checks that the imported row count still matches, verifies the final PR digest, rechecks pending authors and current signing evidence against a complete key snapshot under ten minutes old, and records the roster, key and PR digests. On failure keep checking paused, preserve live receipts and reconcile the source evidence. For a [restored database](hetzner-backup.md#restore-rehearsal-and-failover), provide the independently witnessed live sequence and hash when reopening intake and when activating. A backup from before first activation still requires the full check as well.

Run `node --experimental-strip-types --test tests/hetzner-history.test.mjs tests/hetzner-import.test.mjs tests/hetzner-continuity.test.mjs` to check the handoff offline.


## Independent seed comparison

Record the output of `verify_seed.py` for the staged writer and again on the
paused recovery copy. The read-only check streams every generation-zero body
from SQLite and recomputes its SHA-256, Git blob ID and byte length. It requires
an exact match against the pinned tree, independently of the export path filter.
Compare the counts and index digest across copies. A missing or extra path,
unsupported Lean path, interrupted import or changed body blocks release.
The [proof history reconciliation](proof-history.md) separately covers replaced
and deleted versions and ownership. Only after the recovery window closes,
prepare a [reviewed repository cleanup](hetzner-freeze.md).
