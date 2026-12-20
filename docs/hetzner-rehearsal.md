# Owner-only rehearsal and encrypted metadata

**Only two reviewed files may leave the owners’ systems, encrypted together.** They are `fingerprints.ndjson` and `counts.json`. Submission bodies remain private pending an explicit policy decision. Keep all databases, snapshots, manifests, ledger rows, raw keys, credentials, cohorts, archives, logs and trial results on owner-controlled systems. This procedure never changes production.

## Prepare the metadata

Run in Bash from the trusted tooling checkout with Python 3.10+, Node 24, sqlite3, jq, sha256sum and age. Use existing owner access. Set `PRIVATE` to an absolute directory on encrypted storage, `SNAPSHOT` to an existing consistent local submissions SQLite backup including committed WAL changes, and `RECIPIENT` to the independently verified age public key. If a fresh D1 snapshot is required, use the normal owner backup procedure. Never copy a live SQLite main file on its own.

```bash
set -euo pipefail
umask 077
: "${PRIVATE:?}" "${SNAPSHOT:?}" "${RECIPIENT:?}"
RUN=$(mktemp -d "$PRIVATE/oma-rehearsal.XXXXXXXX")
META="$RUN/metadata"
mkdir "$META"
test "$(sqlite3 -readonly "$SNAPSHOT" 'PRAGMA quick_check')" = ok
sqlite3 -readonly -bail "$SNAPSHOT" <<'SQL' > "$META/counts.json"
SELECT json_object(
  'receipts',(SELECT count(*) FROM sub_receipts),
  'submissions',(SELECT count(*) FROM sub_submissions),
  'queued',count(*) FILTER(WHERE state='queued'),
  'claimed',count(*) FILTER(WHERE state='claimed'),
  'quarantined',count(*) FILTER(WHERE state='quarantined'),
  'rejected',count(*) FILTER(WHERE state='rejected'),
  'accepted',count(*) FILTER(WHERE state='accepted'),
  'landed',count(*) FILTER(WHERE state='landed'),
  'credit_refused',count(*) FILTER(WHERE state IN ('accepted','landed') AND credit='refused'),
  'credit_unsettled',count(*) FILTER(WHERE state IN ('accepted','landed')
    AND credit IS NOT 'ok' AND credit IS NOT 'refused')
) FROM sub_queue;
SQL
sqlite3 -readonly "$SNAPSHOT" 'SELECT DISTINCT lower(handle) FROM sub_submissions ORDER BY 1' > "$RUN/receipt-handles"
```

Match every submission handle, including older shadow and zero-receipt authors, to proven numeric account IDs. Cross-check lease and credit contributors and trusted PR records. A lease is a self-declared handle. A handle alone cannot establish identity after renames or account transfers. Resolve conflicts with the owners. Keep one verified row per account in `$ROSTER`, using this NDJSON shape.

```json
{"kind":"fingerprints","handle":"Alice","userId":123,"fingerprints":["SHA256:<43-char unpadded base64>"]}
```

Use unique IDs and fingerprints. An empty array is valid for a verified account with no current keys. If needed, prepare a reviewed `$ACCOUNTS` roster of handle and userId pairs and use the read-only inventory below on the owner's source host. It checks GitHub's current numeric IDs and public keys. Keep the public-key export local. Never run this lookup on the checker or transfer account credentials.

```bash
python3 -IB tools/hetzner_export.py keys --accounts "$ACCOUNTS" --output "$RUN/owner-keys.ndjson"
ROSTER="$RUN/fingerprints.ndjson"
python3 -IB - "$RUN/owner-keys.ndjson" > "$ROSTER" <<'PY'
import base64, hashlib, json, sys
def fingerprint(line):
    blob = base64.b64decode(line.split()[1], validate=True)
    return 'SHA256:' + base64.b64encode(hashlib.sha256(blob).digest()).decode().rstrip('=')
for line in open(sys.argv[1], encoding='utf-8'):
    row = json.loads(line)
    print(json.dumps(dict(kind='fingerprints', handle=row['handle'], userId=row['userId'],
                          fingerprints=[fingerprint(key) for key in row['keys']])))
PY
```

Have a second owner compare the inventory with trusted ownership records and independently record its `sha256sum`. Set `FINGERPRINTS_SHA` to that approved value. Current key fingerprints cannot prove who held a historical signing key. The importer separately verifies the original signed submission manifests.

Validate the reviewed source through the [rehearsal-only importer](hetzner-export.md#offline-rehearsal-with-a-fingerprint-roster). Rebuild the outbound roster from the four permitted fields. The two counts of submissions and receipts can differ from queue totals because of batches, shadow records and duplicates.

```bash
: "${ROSTER:?}" "${FINGERPRINTS_SHA:?}"
DB="$RUN/stage.sqlite"
node tools/hetzner/admin.mjs "$DB" init
node tools/hetzner/admin.mjs "$DB" import fingerprints "$ROSTER" "$FINGERPRINTS_SHA"
jq -c '{kind,handle,userId,fingerprints}' "$ROSTER" > "$META/fingerprints.ndjson"
test "$(sha256sum "$ROSTER" | cut -d' ' -f1)" = "$FINGERPRINTS_SHA"
jq -e 'length == 10 and all(.[]; type=="number" and .>=0 and .==floor)' "$META/counts.json"
(cd "$META" && sha256sum fingerprints.ndjson counts.json)
```

Inspect both files locally. Once the owners approve those exact contents, set `ROSTER_PIN` and `COUNTS_PIN` to the approved hashes printed above. Encrypt only the two named regular files. Share only `rehearsal-metadata.tar.age` through the approved private channel. Never archive a directory or add another file.

```bash
(
  cd "$META"
  test -f fingerprints.ndjson && test ! -L fingerprints.ndjson || exit 1
  test -f counts.json && test ! -L counts.json || exit 1
  test "$(sha256sum fingerprints.ndjson | cut -d' ' -f1)" = "${ROSTER_PIN:?}"
  test "$(sha256sum counts.json | cut -d' ' -f1)" = "${COUNTS_PIN:?}"
  export COPYFILE_DISABLE=1
  tar -cf - fingerprints.ndjson counts.json | age -r "$RECIPIENT" -o rehearsal-metadata.tar.age
)
```

**Stop here for a metadata request.** This package cannot prove compiler parity, restore the receipt chain or enroll keys.

## Optional local rehearsal on owner systems

Everything below stays within the owner environment. Use the same shell and the fresh fingerprint-only stage above. Keep all production checkers, credit settlement and intake running. Record the full reference input commit `MAIN`, complete local Git mirror `MIRROR`, trusted backup root `BUCKET`, independently recorded receipt checkpoint `SEQ` and `HASH`, compiler image, review flags and capture times in the owner's release log. D1, Git and PostgreSQL snapshots do not automatically share one baseline.

```bash
: "${MIRROR:?}" "${MAIN:?}" "${BUCKET:?}" "${SEQ:?}" "${HASH:?}"
export GIT_NO_LAZY_FETCH=1 GIT_NO_REPLACE_OBJECTS=1 GIT_ALLOW_PROTOCOL=
BODIES="$RUN/bodies"
mkdir "$BODIES" "$RUN/local"
sqlite3 -readonly "$SNAPSHOT" 'SELECT seq,entry_hash FROM sub_receipts ORDER BY seq DESC LIMIT 1' > "$RUN/summary.txt"
```

A landed or accepted file already has a check decision. Missing, held, withheld and owed credit still block final migration. Preserve refused credit as terminal, separate from paid awards. Reconcile against the ledger without changing snapshots or overriding a hold.

For each `hf` object, copy the exact raw bytes from the owner's locally mounted bucket backup. The object layout comes from `lib/hfbucket.ts`. If no external objects are referenced, use an empty directory for `BUCKET`. Missing or changed objects require a fresh backup or recovery from the verified mirror. Never substitute Git's current version of a file.

```bash
python3 -IB - "$SNAPSHOT" "$BUCKET" "$BODIES" <<'PY'
import hashlib, pathlib, re, sqlite3, sys
source, bucket, out = map(pathlib.Path, sys.argv[1:])
db = sqlite3.connect(source.resolve().as_uri() + '?mode=ro', uri=True)
for sha, size, store in db.execute("SELECT sha256,size,store FROM sub_blobs"):
    if store == 'd1':
        continue
    if store != 'hf' or not re.fullmatch('[a-f0-9]{64}', sha):
        raise SystemExit('unexpected blob metadata')
    source = bucket / 'blobs' / sha[:2] / (sha + '.lean')
    if source.is_symlink() or not source.is_file() or source.stat().st_size != size:
        raise SystemExit('missing or invalid body ' + sha)
    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != sha:
        raise SystemExit('body checksum mismatch ' + sha)
    with (out / sha).open('xb') as f:
        f.write(data)
PY
```

### Owner-only ledger reconciliation

Using the owner's existing read-only PostgreSQL connection, run the following from the trusted checkout. This requires complete visibility under row-level security. Check totals against independent ledger counts. Keep every raw result with the owners.

```bash
(
  cd "$RUN"
  psql -XAtq -v ON_ERROR_STOP=1 <<'SQL'
BEGIN TRANSACTION ISOLATION LEVEL REPEATABLE READ READ ONLY;
\o identity-candidates.ndjson
SELECT json_build_object('handle',handle,'userId',subject::bigint)
FROM public.oma_identities WHERE provider='github' AND handle IS NOT NULL
AND subject ~ '^[1-9][0-9]*$' ORDER BY lower(handle);
\o lease-handles
SELECT DISTINCT lower(handle) FROM public.oma_leases ORDER BY 1;
\o credit-candidates.ndjson
SELECT row_to_json(s) FROM public.oma_solutions s
 WHERE verdict='accepted' AND pr_url NOT LIKE '%#closed' ORDER BY pr_url;
SELECT row_to_json(e) FROM public.oma_events e WHERE kind='shorter' ORDER BY id;
\o
COMMIT;
SQL
)
```

### Build a non-final input

Use the flag files from the recorded baseline. Set `MAINTAINER_FLAGS` and `COMMUNITY_FLAGS` to their approved local copies. The usual paths are `content/open_review.json` and `content/community_review.json`. Check their versions before using current files for an older replay.

```bash
: "${ROSTER:?}" "${MAINTAINER_FLAGS:?}" "${COMMUNITY_FLAGS:?}"
python3 -IB tools/hetzner_export.py catalogue --repo "$MIRROR" --commit "$MAIN" \
  --output "$RUN/catalogue.ndjson" > "$RUN/catalogue-record.json"
CATALOGUE_SHA=$(jq -er .sha256 "$RUN/catalogue-record.json")
test "$(sha256sum "$ROSTER" | cut -d' ' -f1)" = "${FINGERPRINTS_SHA:?}"
printf '%s\n' "$CATALOGUE_SHA" > "$RUN/local/catalogue-sha256"
node tools/hetzner/admin.mjs "$DB" import catalogue "$RUN/catalogue.ndjson" "$CATALOGUE_SHA"
python3 -IB tools/verify_seed.py --repo "$MIRROR" --commit "$MAIN" \
  --database "$DB" --manifest "$CATALOGUE_SHA" > "$RUN/local/seed.json"
node tools/hetzner/admin.mjs "$DB" history "$SNAPSHOT" "$BODIES" > "$RUN/local/head.json"
node tools/hetzner/admin.mjs "$DB" verify "$SEQ" "$HASH"
node tools/hetzner/admin.mjs "$DB" reviews "$MAINTAINER_FLAGS" "$COMMUNITY_FLAGS"
```

Use exactly `history SNAPSHOT BODIES`, without `final`. Compare the reported head to the first line of the private summary. The independent checkpoint can be an earlier prefix. Do not run `prepare.sql`, `tail`, `fence`, `intake`, `activate`, `import pr`, the checker or credit sender against this input. A redacted stage cannot become the production writer. Keep the raw baseline immutable. Start again in a fresh directory after a failed or changed input.

### Select cohorts before observing trial results

Use disjoint inclusive receipt ranges across all runs. Record the original classifications and exclusions. These candidate ranges split when a sequence is missing, ineligible or changes class. A queued file with a prior attempt, claim, reason or retry timestamp goes to separate investigation. A clean row alone cannot prove eligibility. Check older PR priority, local prerequisites, flags, previously returned claims and source lane logs. A legacy submission whose own mode is `shadow` has no live queue decision and cannot be used for either comparison.

```bash
sqlite3 -readonly -header -csv "$SNAPSHOT" <<'SQL' > "$RUN/candidates.csv"
WITH classes AS (
 SELECT r.seq, CASE
 WHEN s.state IS NOT 'live' OR q.seq IS NULL THEN 'outside-live'
 WHEN q.state IN ('accepted','landed','rejected') THEN 'replay'
 WHEN q.state='queued' AND q.claim IS NULL AND q.retry_at IS NULL
   AND q.reason IS NULL AND q.attempts=0 AND NOT EXISTS
   (SELECT 1 FROM sub_claim_files f WHERE f.seq=q.seq) THEN 'shadow'
 ELSE 'hold-or-investigate' END AS phase
 FROM sub_receipts r LEFT JOIN sub_submissions s ON s.id=r.submission
 LEFT JOIN sub_queue q ON q.seq=r.seq AND q.submission=r.submission
), runs AS (SELECT *,seq-row_number() OVER (PARTITION BY phase ORDER BY seq) AS grp FROM classes)
SELECT phase,min(seq),max(seq),count(*) FROM runs GROUP BY phase,grp ORDER BY min(seq);
SQL
```

Set `PHASE`, `FIRST` and `LAST` to one approved range for this local trial. Replay requires the **pre-landing** catalogue. For shadow, capture the queued inputs before any old check, then collect a later consistent reference copy containing the old lane's final decisions. Preserve the same baseline pin. A queue export cannot attest the original compiler inputs. A missing baseline requires a fresh controlled reference check. Keep claims, quarantines, undecided reviews and deferrals in the private accounting until resolved. Never relabel them to meet the sample counts.

```bash
[[ $PHASE == replay || $PHASE == shadow ]]
[[ $FIRST =~ ^[1-9][0-9]*$ && $LAST =~ ^[1-9][0-9]*$ ]]
awk -F, -v p="$PHASE" -v a="$FIRST" -v b="$LAST" \
  '$1==p && $2<=a && a<=b && b<=$3 {ok=1} END{exit !ok}' "$RUN/candidates.csv"
TRIAL=$(node tools/hetzner/parity.mjs prepare "$DB" "$RUN/local" "$PHASE" "$FIRST" "$LAST")
```

Only use the new trial copy on isolated owner systems. Follow [the parity guide](hetzner-parity.md) for private worker checks, independent translation review and comparison. If the check would require sharing any inputs outside that boundary, stop. For `REFERENCE` use the consistent legacy snapshot with all decisions complete. Run the following only after the trial finishes, keeping both exports local.

```bash
node tools/hetzner/parity.mjs legacy "$REFERENCE" "$PHASE" "$FIRST" "$LAST" "$CATALOGUE_SHA" > "$RUN/local/reference.ndjson"
node tools/hetzner/parity.mjs hetzner "$TRIAL" > "$RUN/local/trial.ndjson"
```

### Reconcile proof ownership separately

Use a distinct run with the catalogue and ledger pinned to the same historical boundary. Only the catalogue capture, commit pins and ledger extracts above are needed for this part. Use `$CREDITS` for the reviewed math-proof rows from `credit-candidates.ndjson`. Keep the full ledger and audited exclusions privately. Exclude synthetic reduction closures and non-proof rows. Preserve deleted proof records, original integer points, author, timestamps and complete URLs. For `$LINKS`, independently reconstruct each first-parent addition or changed proof body from trusted publisher records, signed receipts and landing commits. See [proof history](proof-history.md) for the exact link format and exceptional pre-credit procedure. Author names or Git titles alone cannot supply this file.

```bash
: "${CREDITS:?}" "${LINKS:?}"
python3 -IB tools/proof_history.py --repo "$MIRROR" --commit "$MAIN" \
  --source "$RUN/catalogue.ndjson" --manifest "$CATALOGUE_SHA" \
  --credits "$CREDITS" --links "$LINKS" --output "$RUN/proof-archive" > "$RUN/archive-record.json"
ARCHIVE_SHA=$(jq -er .archive_sha256 "$RUN/archive-record.json")
test "$(sha256sum "$RUN/proof-archive/history.sqlite" | cut -d' ' -f1)" = "$ARCHIVE_SHA"
```

All inputs, archives, proofs, attribution records and trial results stay with the owners. No transfer of submissions is authorized.
