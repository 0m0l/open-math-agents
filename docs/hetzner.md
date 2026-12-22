# Moving math submissions to Hetzner

Implementation and release procedure for [proposal #325100](https://github.com/lefttosolve2/open-math-agents/pull/325100). A merge alone must never transfer write authority. Rehearse this sequence first using disposable copies and separate credentials.

## Service boundary

Preserve the public URLs, named accounts, sessions, SSH keys, signing namespaces, commands, receipt links and pending deliveries. A migration that needs anyone to sign in again, create a key, change an environment variable or issue a new command is blocked. Run the [identity checks](hetzner-export.md#identity-continuity) on the owner side before changing any route. Optional submit-only keys are independent of this transition.

The client retains checked bytes and the delivery journal locally, including the account and destination. After a lost response it can identify a committed submission without filing again. Keep `.oma/batch`. Only a batch bound to its destination and account at enqueue time can resume automatically. An older client can overwrite `.oma/me` without changing queued work. Keep the existing delivery path available until all unbound batches have drained under their original accounts or been reconciled independently. Verify automatic delivery for every installation, including PR-only contributors, before switching. Never infer ownership from a handle or lease, forward a GitHub access token to the site, or execute downloaded client code automatically.

The coordinator runs on Hetzner. Its SQLite database on durable local storage owns account bindings, credentials, contents, receipts, pending work, worker leases, verdicts, catalogue versions and earned credit. A single write transaction publishes a checked file, updates the queue and records its credit. The pool uses local copies of pinned Lean dependencies and fetches inputs by content hash from this coordinator. It needs no GitHub, external bucket, profile service or external verifier. Keep the verdict protocol independent of any future provider.

Existing URLs can pass through the site's HTTPS ingress. Only the handoff consults the old receipt database. After switching, the public submission routes can also be served directly by the Hetzner reverse proxy at the same hostname. Existing profile display and desk features still use the website's data services. A profile outage delays publication without stopping receipt issuance, checking or recording earned credit. GitHub remains an identity provider for account linking and periodic SSH key refresh. Submission, verification, publication and credit recording use local data. Keep GitHub credentials out of the coordinator service. Older clients may still contact GitHub for local setup, identity lookup or PR creation. Require evidence that every installed client can continue in its normal workflow before disabling an existing path.

## Before admitting traffic

1. Provision a private Linux coordinator with a maintained Node version supporting type stripping and `node:sqlite` (Node 24 LTS), local SSDs, synchronized clock and a separate Hetzner recovery host. Use a dedicated user, read-only release directory, mode 0700 state directory and umask 077. Keep database, WAL and SHM together. Use a single writable database with WAL and FULL synchronization. Never run two writable copies or share this file over a network filesystem.
2. Build and register at least two [independent checking hosts](hetzner-worker.md). Keep their signing keys outside disposable containers. Pin each image by digest. Run actual Lean, replay, network isolation and resource-limit checks. A slot claims one file at a time for bounded memory, individual renewal and recovery. No untrusted process persists between submissions.
3. Rehearse [export, history and tail import](hetzner-export.md) and [backup and recovery](hetzner-backup.md). Verify the release against the [parity procedure](hetzner-parity.md). Require identical decisions on 5,000 replays, at least 99.9% agreement on 20,000 side-by-side decisions, investigation of every difference, no incorrect acceptances or duplicate credit, and a clean acceptance audit. At ten times observed input, require p95 claim-to-verdict under 15 minutes. Keep trial credentials, databases, storage and outbound credit completely separate.
4. Stage the public site code before advertising the new client. Apply profile ledger migrations through `035_events_once.sql`, then `036_submission_identity.sql` on the account database. Configure [profile delivery](hetzner-credit.md) if using the existing site. Use different, independently generated 32-byte random secrets in lowercase hex for `OMA_HANDOFF_KEY`, `OMA_ENROLLMENT_KEY` and `OMA_PROJECTION_KEY`. The first is temporary and shared only by the coordinator and compatibility ingress. The second belongs to the site and coordinator. The third belongs to the site and credit sender. Keep all secrets out of logs, URLs, job inputs and public build variables.
5. Pre-stage the verified catalogue and credentials, stop legacy math checkers and publishers and let active work and credit deliveries finish. Keep legacy submission intake live. Run `python3 -I tools/hetzner_lanes.py` to inspect activity. A repository maintainer runs it with `--retire` and repeats the read-only check until it reports `drained`. Also stop external runners, mirrors that write queue state and independent merge processes. Once the previous scheduler is drained, set the repository variable `OMA_PROPOSAL_CLOCK=enabled` to schedule `proposals.yml` every 30 minutes. Confirm a successful scheduled run. Verify existing proposal, physics and biology paths independently. Freeze math edits on main at the approved final commit, reconcile the catalogue against it, install `prepare.sql` and complete the final history and tail checks.

## Serving configuration

Run the following command as a supervised service from the release directory. Start it privately in advance. It binds only to loopback. Use graceful termination and restart on failure.

```sh
umask 077
export PORT=8080
node tools/hetzner/service.mjs "$DB"
```

Use three separate HTTPS listeners. Give the website and each checker its own client certificate. Use different trusted issuers for the two roles. Refuse missing certificates and credentials for the wrong role. On the public listener, strip all handoff headers and refuse private paths. Use a server certificate valid for the origin name.

The site operator must upload the [website client certificate](https://developers.cloudflare.com/workers/runtime-apis/bindings/mtls/) and set the repository variable `OMA_COORDINATOR_CERT_ID` to its identifier. Use a DNS-only origin with a publicly trusted server certificate. The deployment binds `OMA_COORDINATOR_TLS` to the certificate. Keep this variable set on all later deployments. Test its presence on an isolated Worker before setting either origin. The [worker guide](hetzner-worker.md) covers the separate checker certificate. Test renewal with both valid certificates before retiring the old one.

Terminate TLS at a trusted reverse proxy. Limit request rates per source before proxying and enforce body and connection limits. The JSON ceiling is 10,064,000 bytes. Keep ingress and upstream timeouts aligned, disable redirects, redact credentials and avoid caching mutable responses. The service limits concurrent requests and enforces per-handle quotas. Set `HZ_DB_MAX_BYTES` below real disk capacity with room for WAL, backups and import batches. `HZ_SITE_BYTES_PER_DAY` bounds aggregate daily intake. Defaults are 500 GB and 20 GB respectively. Size them for actual storage. Set `HZ_RESERVE_BYTES` for emergency writes, database checkpoints and backup space. The default is 4 GiB. Keep space for an uncompressed snapshot and its archive. If free space drops below the reserve plus two copies of all possible uploads in progress, health and new submissions return 503. Existing receipt reads stay available. Alert on `storageReady: false` and add space before resuming uploads.

Use a supported SQLite version that includes the [WAL reset fix](https://www.sqlite.org/wal.html#walreset). Check `node -p process.versions.sqlite` on all writer and credit processes. Use SQLite 3.51.3 or later, or a release with a verified backport. Install proof history only with the database offline.

| Access | Routes |
| --- | --- |
| Public reads | `/api/submit`, `/api/submissions/<id>`, `/api/receipts`, `/r/<seq>`, `/api/queue`, `/api/imports/<pr>`, `/api/catalogue` and published `/api/files/<sha256>` |
| Public writes | `POST /api/submit` only |
| Website backend | `POST /api/catalogue/status`, `GET /api/history?handle=…`, and authenticated `POST /internal/keys` and `POST /internal/verify-key` with the enrollment secret |
| Checking hosts | `POST /api/pool/{claim,renew,release,verdict}` plus read routes. Unpublished bodies require an active claim by that host |
| Local monitoring | `GET /healthz` and database inspection. Administrative commands run locally only |

Restrict private paths to backend or worker networks where applicable. Deny every other path. Never log the Authorization or handoff headers. Only the authenticated compatibility route may forward the handoff headers. Strip them from direct public traffic. Keep access for the website backend to both public and website routes. Test that the coordinator origin is different from the site origin and does not redirect.

The public source link `GET /api/catalogue?source=1&path=proofs/example.lean` resolves a published path to a same-site immutable file. Pass its relative Location header through unchanged. Never cache the lookup. Purge old rendered pages when switching the site. Keep signed receipt citations and historical PR links intact.

Test a GitHub outage before release. Use an existing site login and a pinned warm checkout with `tools/oma.sh setup --offline`. For cold installs, a trusted Formal Conjectures mirror can be specified with `OMA_FC_URL`. Supply Lean and Mathlib separately. Block GitHub egress for the test client and coordinator, file a proof, check the receipt, read the accepted bytes and verify a single credit. Also check the desk, signed country and token reports, then revoke the test key and verify immediate refusal. First-time GitHub account linking and cold dependency downloads are separate from this exercise.

## Switching the writer under live traffic

1. Set only `OMA_HANDOFF_ORIGIN` to the coordinator HTTPS origin on the legacy site, with no trailing slash, and configure the handoff secret on both sides. Leave `OMA_HETZNER_ORIGIN` unset. Deploy to every ingress instance and test on a separate rehearsal database first. Traffic still uses the original writer. Use strongly consistent primary reads of `SUBMISSIONS` during this interval.
2. Set `SEQ` and `HASH` from the last verified legacy checkpoint. Perform these commands on the private coordinator. An armed service answers `/healthz` with 503 and `armed: true` until confirmation. Keep it reachable by the compatibility ingress during this phase. Do not remove it from that route on an armed health response.

```sh
node tools/hetzner/admin.mjs "$DB" verify "$SEQ" "$HASH"
python3 -IB tools/hetzner_refresh.py --accounts "$ACCOUNTS" --db "$DB"
node tools/hetzner/admin.mjs "$DB" continuity "$ACTIVE" "$ACTIVE_SHA"
node tools/hetzner/admin.mjs "$DB" intake "$SEQ" "$HASH"
node tools/hetzner/admin.mjs "$DB" fence > fence.sql
```

3. Run the exact generated SQL once against the original writer. It expires ten minutes after the oldest key observation. Pause the refresh timer between this final refresh and promotion. Resume it immediately after promotion or a confirmed abort. It checks the head, submission count, arrival cursor, live reservations, queue revision, outstanding claims and installed triggers in one conditional insert. A new filing, even a duplicate with no new receipt, prevents the switch. So does any late verdict or credit update. On an empty result or ambiguous response, read `SELECT v FROM sub_meta WHERE k='hz_fence'` on the primary. If absent, the old writer remains live. Run `stop-intake` on the private copy and repeat the tail, refresh, continuity and checkpoint steps. If the queue revision changed, [repeat the final snapshot on fresh staging](hetzner-export.md#arrivals-during-the-final-copy). Never force the row or remove an existing fence.
4. Once the value equals `SEQ:HASH`, request `GET /api/submit` through the original public URL. The first authenticated ingress request confirming this exact checkpoint promotes the new writer. A request straddling the legacy fence may be retried through that same ingress. Verify `/healthz`, old receipt links and a real test filing with its author's consent. Compare the public chain across the boundary. Set `OMA_HETZNER_ORIGIN` to the same coordinator origin on the site and remove the temporary handoff configuration once all instances are updated. Retire the shared handoff secret. The old queue mutation and verdict paths are now retired. Keep the old database read-only for audit.
5. Repeat the existing-session, signed agent and pending delivery checks without changing the user environment. Verify current key removals and rotations reach all signed endpoints. Keep the new checker pool paused while importing PRs.

## Preserving priority and retiring math PRs

Keep proposals, infrastructure, physics and biology open to contributors. The updated client never submits math through GitHub. An unchanged PR-only client cannot be cut off. Require a verified no-action transition for it before retiring math workflows. Reconcile filings made while changing intake.

A lost response can leave the site with a receipt and the contributor with a new fallback PR, or leave GitHub with the only copy. Include late PRs in the inventory until every installation can deliver without that fallback. Compare numeric author, path, exact bytes and filing priority against receipts before any closure. Do not treat a PR alone as evidence that the site received a file. An unresolved legacy filing blocks activation.

The [PR ledger](pr-ledger-put.md) gives a PR precedence over a site receipt at exactly the same filing time. The coordinator preserves both original timestamps, breaks ties within each source by receipt sequence and advances the next filing if the first is rejected. Compare exported times with authoritative per-path records for edited and reopened PRs. The opening time alone cannot establish priority in those cases. Resolve disagreements before import.

Before upgrading a rehearsal database, stop its writers and workers, verify a backup and test the upgrade on a separate copy. The first open rebuilds pending priority indexes atomically. If a changed priority would displace a claim, human review or pending second verdict, the upgrade rolls back. Reconcile outstanding work using the prior release. Never restore an older snapshot over later receipts.

Before activation, [verify every seeded body](hetzner-export.md) and [preserve historical proof versions and attribution](proof-history.md). After verifying intake and receipt links, owners can run the [manual audit of open PRs](pr-limit.md). It leaves every PR open. Any future closure policy requires separate owner approval and activation. Keep legacy Git objects available through the recovery window.

Reconcile the final PR inventory through the cutoff. Preserve original author IDs, timestamps and heads, including changes while intake was switching. Follow [the import procedure](hetzner-export.md) for all eligible files. `/api/imports/<pr>` gives receipt links for each imported file. Check the original ledger for missing or reordered filings. Imported files undergo the same verification as new arrivals. Confirm any exceptions individually. No bulk PR close or credit happens during import. Prepare the [fresh full export](hetzner-export.md) and its independent digest. First activation checks these against all imported filings.

```sh
node tools/hetzner/admin.mjs "$DB" reviews content/open_review.json content/community_review.json
node tools/hetzner/admin.mjs "$DB" verify "$SEQ" "$HASH"
node tools/hetzner/admin.mjs "$DB" activate "$ACTIVE" "$ACTIVE_SHA" "$PRS_SHA" "$FULL_PRS" "$FULL_PRS_SHA"
```

These commands cover initial migration. For a restored database use the [witnessed recovery commands](hetzner-backup.md#restore-rehearsal-and-failover), including before first activation. Enable the pool only after all release criteria are met. Resync reviews on each trusted review update. Start profile delivery and [daily public snapshots](hetzner-snapshot.md). Publish the snapshot location alongside the independently recorded chain head. The [credit checker](credit-check-cron.md) writes two legacy status snapshots and is outside the automated math workflow drain. Archive its last results. Before retiring that workflow, verify equivalent missing and duplicate credit alerts, stop the schedule and manual dispatch, and confirm all runs have finished. Keep legacy code isolated until the recovery window closes, then remove obsolete deployment bindings, secrets and disabled workflows in coordination with their owners.

## Translation review

The checker can verify that a new statement compiles. A person must still compare its meaning with the source problem before publication. Review holds keep priority but grant no credit and release no dependencies. Reviewers receive the exact untrusted bytes from a local operator. Inspect them as text and never execute them on the coordinator.

```sh
umask 077
node tools/hetzner/admin.mjs "$DB" statements
node tools/hetzner/admin.mjs "$DB" statement-file "$RECEIPT" > review.lean
sha256sum review.lean
node tools/hetzner/admin.mjs "$DB" statement "$RECEIPT" "$SHA256" approve "$REVIEWER" "$REFERENCE"
```

Record an independent reviewer's verified handle and a stable review reference. The operator authenticates the reviewer outside this command. The author cannot sign off their own submission. Use `reject` for a mistranslation and `recheck` to discard the current compiler vote after a verifier revocation. A failed operation leaves the review pending. This applies to rehearsal databases too.

## Operation and recovery

- Monitor submission success, latency, throttling, oldest pending filing, queue depth, lease timeouts, worker fault rate, disagreements, unprojected credits, free space, WAL growth and last tested backup. Alert immediately on a divergent checkpoint, disagreement, halted pool or unexpected receipt failures. Page on a projection backlog older than five minutes. Measure usable slots from observed arrival rate times check duration, including retries, verification sampling and spare capacity for loss of a host.
- A 2% sample of prospective acceptances requires another worker at the same generation. Disagreement halts decisions. Intake remains available. Run `pause` to stop checking, `revoke WORKER` to disable a host, investigate its signed results, then `retry SEQ` to reset a quarantined item. Disputed work still needs two fresh approvals. The [worker procedure](hetzner-worker.md) covers reproducible timeouts. After reconciliation resume with `activate "$LIVE_SEQ" "$LIVE_HASH"` using the [independently witnessed current head](hetzner-backup.md#restore-rehearsal-and-failover). If intake advanced, refresh the witness and retry.
- Before a fence commits, withdraw the handoff configuration to keep using legacy intake. After it commits, never point clients back to the old writer. For an application regression keep the latest database, roll back to a compatible service release and recheck the published head. Pause checking independently. Use `stop-intake` if receipt integrity is uncertain.
- After `stop-intake`, `/api/queue` reports `live: false` and submissions return 503. `/api/queue?view=earliest` keeps `live: true` on purpose: it says that filing order is still readable, so older batch clients keep honouring earlier receipts. Use `live` from `/api/queue` without `view` to tell whether intake is open.
- A single writer simplifies ordering. It does not provide automatic host failover. Keep independently checked backups on another Hetzner host. Fence the failed host before recovery. A stale copy must stay closed until every acknowledged receipt, key revocation and credit has been reconciled. A planned live handoff and crash recovery have different availability guarantees.
