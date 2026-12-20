# Retiring the frozen Lean directories

Use this procedure only after completing the [Hetzner migration](hetzner.md),
including parity, imported proof history, profile credit, migration of eligible PRs, and recovery
rehearsals. Keep the original Git tree through the recovery window. Confirm
the legacy merger, math PR checkers and publishers are drained and all live
readers use the coordinator. Keep proposals, physics and biology separate.
A freeze removes tracked files in a subsequent reviewed commit. It never
rewrites history or reclaims space in historical Git objects.

## Recovery evidence

1. Save a [private backup](hetzner-backup.md) from the promoted coordinator
   after activation and at least one new accepted generation. Independently
   record the backup checksum and receipt checkpoint. On the recovery host
   restore it into a new paused database. Check receipt status, attribution,
   key revocations and unsettled credit. Never enable intake on that copy.
2. Run the [snapshot exporter](hetzner-snapshot.md) on that exact restored
   checkpoint using the same Node and zlib versions as the planner. Publish
   the immutable objects under the retained archive origin. Avoid replacing
   a newer latest.json with the rehearsal checkpoint. Record the publisher's
   JSON independently. Re-download its immutable manifest and every page
   over HTTPS into a separate directory. Do not mix in private backup files.
3. Record the following JSON in a private change record. Use actual trusted
   values. `snapshot` is the complete JSON returned by snapshot.mjs and
   `recovery` is the complete JSON returned by backup.mjs create. `head` is
   the exact Git HEAD for the prospective cleanup. `archive` must end in a
   slash. The three confirmations are operator attestations. Set them to
   true only after verifying the corresponding evidence.

```json
{
  "snapshot": {},
  "recovery": {},
  "head": "<40 lowercase hex digits>",
  "archive": "https://archive.example.org/catalogue/",
  "publicDownloadVerified": false,
  "legacyLanesDrained": false,
  "recoveryWindowClosed": false
}
```

## Generate a review bundle

Use a private temporary filesystem with room for a restored database and
a regenerated public archive. The repository must already have the pinned
commit and its trees. A sparse checkout is sufficient.

```sh
umask 077
node --experimental-strip-types tools/hetzner/freeze.mjs \
  "$REPO" "$BACKUP" "$DOWNLOADED_PUBLIC" "$CHECKPOINT_JSON" "$NEW_OUTPUT"
```

The planner restores the private archive, validates the receipt chain and
blob digests, regenerates the public export, compares the trusted pointer,
and checks every downloaded object. It requires a completed migration,
no verification dispute, unchanged Git trees and a generation-zero match
for every Lean path and blob. No live service or Git reference is changed.
A failed or interrupted run has no usable bundle. Require a zero exit and
a final review.json. Keep private operational files outside the repository.

## Review and release

* Compare the recorded head again before preparing a dedicated cleanup PR.
  Review the count and SHA-256 of remove.nul. Only its exact NUL-delimited
  generation-zero paths are candidates for removal. Never remove a whole
  directory. Preserve unrelated files. A changed head requires a new plan.
* The matching overlay contains three README pointers and two data files.
  Apply both together in the reviewed change. Do not commit the backup,
  receipt inventory, review.json, or removal list. The planner intentionally
  has no apply mode.
* The static build uses the digest-pinned projection of accepted statement
  signatures and proof IDs. It retains the original inputs for the 16
  reviewed OEIS edition tests. This projection supports offline builds.
  It is distinct from the authoritative live catalogue. Check the coordinator
  updates for new acceptances and refresh the projection on data releases.
* In the candidate checkout run the catalogue integrity and freeze tests,
  both build scripts, the normal deploy build, and the complete site checks.
  Compare statement counts and solved problem classification. Confirm old
  URLs resolve via the site or the pinned historical commit. Stop if any
  active workflow still reads mutable Git paths. The old PR inventory and
  pending-review scripts are historical tools after the switch.
* After release, verify public manifest retrieval and a cold recovery from
  each retained copy. Roll back a bad cleanup by reverting that commit.
  Keep the promoted coordinator authoritative throughout.
