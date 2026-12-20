# Historical proof ownership at cutover

The current proof and the first credited solution often have different authors.
Before enabling claims, archive both independently on a trusted offline host.
This check reads a frozen catalogue and complete first-parent history. It never
fetches, pushes, calls the site, replays a credit or edits the staging database.

## Inputs

Use the full local mirror and exact commit from [the export](hetzner-export.md).
Keep the independently recorded SHA-256 of catalogue.ndjson. A sparse working
tree is fine. A shallow clone or a missing historical blob stops the check.

Export credit rows from the same cutoff in a consistent database snapshot. In
a read-only transaction these queries produce one JSON value per row. Use
unaligned, tuples-only output with no headers, for example psql -XAtq. Preserve
the full ledger separately along with other account and receipt backups.

```sql
BEGIN TRANSACTION ISOLATION LEVEL REPEATABLE READ READ ONLY;
SELECT row_to_json(s) FROM public.oma_solutions s
 WHERE verdict = 'accepted' AND pr_url NOT LIKE '%#closed'
 ORDER BY pr_url;
SELECT row_to_json(e) FROM public.oma_events e
 WHERE kind = 'shorter' ORDER BY id;
COMMIT;
```

Combine the two outputs in credits.ndjson. Limit this input to actual math
proofs. Closure by reduction creates a synthetic #closed solution without a
proof file. Preserve those awards in the full ledger. Keep an audited record of
any additional exclusions, such as non-mathematics rows. Do not remove a record
merely because its file is gone. Supply the original numeric points, handle,
problem_id and pr_url for accepted solutions, and detail for shorter events.
The archive retains each complete supplied credit row including points, dates
and other metadata. Protect it like the source database.

Independently reconcile a links.ndjson file against trusted publisher records.
Supply one row per addition or changed body on the first-parent chain. Use the
exact landing commit, path, Git blob ID, historical handle and complete credit
URL, including the path fragment for a batch or a site receipt. For example

```json
{"commit":"1111111111111111111111111111111111111111","path":"proofs/A.lean","git_blob":"2222222222222222222222222222222222222222","handle":"Alice","url":"https://github.com/lefttosolve2/open-math-agents/pull/42"}
```

The example hashes are placeholders. For a merged branch use the merge commit
on main, not the side-branch commit. Check the original PR merge records or
the D1 receipt, landed SHA and signed manifest when producing these links.
Git author names, titles and trailers alone are insufficient evidence. The
tool trusts the exports. It cannot establish account ownership independently.
Reconcile historical handles against numeric user IDs during account import.

## Run and inspect

```sh
python3 -I tools/proof_history.py --repo "$MIRROR" --commit "$MAIN" \
  --source catalogue.ndjson --manifest "$CATALOGUE_SHA" \
  --credits credits.ndjson --links links.ndjson --output proof-archive
```

Choose a fresh, private output directory on a volume with enough space for
all historical proof contents. Success produces history.sqlite and immutable
bytes stored at blobs/<first two hex characters>/<sha256>. The provenance
table records the pinned commit, catalogue digest and both export digests.
Save these pins and the source exports independently. Include the archive in
backup and restore drills. It is an offline audit artefact, outside the live
credit delivery queue. No new points should be awarded by this import.

```sql
SELECT v.rev,v.path,v.sha256,c.handle,c.kind,c.url
FROM versions v LEFT JOIN credits c USING(url)
WHERE v.path='proofs/A.lean' ORDER BY v.rowid;
SELECT p.path,p.sha256,c.handle,c.url FROM current p JOIN credits c USING(url)
WHERE p.path='proofs/A.lean';
```

Rows with a null blob in versions record deletions. The prior versions remain
available. File mode changes that retain the same regular-file bytes do not
create a new award. Re-additions require their own solution link. Replacements
require a distinct shorter event. Ambiguous links, missing credits, truncated
event details, historical maintenance edits without a corresponding award,
restored versions using an old credit URL, or disagreement with the final seed
block publication. Resolve these exceptions with the original maintainers and
ledger evidence before switching. Never fabricate a link to pass the check.

Run `python3 -IB tests/test_proof_history.py` for the offline fixtures.

## Pre-credit administrative files

A file published by maintainers before awards existed may genuinely have no
solver. Only after independent review, specify the last pre-credit commit on
the first-parent chain with `--administrative-through "$LAST_PRE_CREDIT"`.
In links.ndjson use an explicit exception for each such version, for example

```json
{"kind":"administrative","commit":"1111111111111111111111111111111111111111","path":"proofs/A.lean","git_blob":"2222222222222222222222222222222222222222","evidence":"Reviewed maintainer import, archive record 77"}
```

The exception contains no handle, URL or invented award. Retain the reviewed
boundary and evidence with the private export. Each exception must correspond
to an actual version at or before that boundary. Existing credit rows must
still reconcile one to one with ordinary version links. A late missing
projection or an unresolved historical identity does not qualify.

## Install on the private staging copy

Import the approved account roster and catalogue first. Include historical
PR contributors even if they have no receipts or active SSH keys. Check each
numeric ID against independent publisher records. The installer binds each
credited handle to the approved account. It cannot verify the initial choice.
Stop other processes using the private database.
Independently record and check the archive_sha256 printed by the successful
build against history.sqlite. Keep the approved directory immutable.

```sh
python3 -I tools/proof_history.py install --database "$DB" \
  --archive proof-archive --sha256 "$ARCHIVE_SHA256"
```

A single SQLite transaction compares both catalogue pins and the entire
generation-zero proof set, stores holder and solver metadata in hz_holders,
and preserves history.sqlite as ordered hz_archive_chunks. The bytes of prior
versions absent from the published catalogue go into private hz_archive_blobs.
No historical filing enters the pending work or credit queues. Checkpoints
with seeded proofs require the attribution index to enable intake and the
pool. A failed install rolls back. Retry on the same offline staging copy after
correcting the inputs. A successful install is immutable.

Seal the receipt history before enabling intake. Intake, activation and backup
checks recompute the attribution digest from holder rows, original account
bindings and legacy proof receipts. SSH key rotation leaves those bindings
unchanged. Each site link needs the original paid receipt, author, path, body
and landing revision. For acceptance before mirroring, verify the mirror
revision independently on the legacy source. Every paid legacy proof must
link to a solution or shorter event. Keep terminal refusals separate. Never
invent awards for administrative versions or reduction closures.

An older installation without the digest cannot pass these checks. Before
cutover, install the approved archive on a fresh private staging database
with the reviewed roster and catalogue. Repeat the sealed history and tail
checks. Preserve the old copy. Do not generate a digest from an existing
holder table or replace an active writer with a pre-cutover copy.

Use the [normal coordinator backup](hetzner-backup.md). Backup and restore
verify the embedded archive digest and check the count and hash of private
bodies. The private tables include deleted source and ledger evidence. Always
protect these copies separately from the public downloadable snapshot.

For each proof, GET /api/catalogue?path=proofs%2FA.lean returns the version
author, the original credited solver, and a previous link where a new version
superseded an existing one. Follow that link for earlier public generations.
The generation-zero entry cites its historical commit. The pre-cutover archive
remains private. Uncredited administrative authors or solvers remain null.
GET /r/<seq> returns the attribution at its own generation. Each subsequent
replacement produces a shorter event and leaves the original award intact.
