# Accept mirror (tools/accept_mirror.sh)

Status: OFF by default (`SITE_ACCEPT_MIRROR` unset or not `1`). Go-live order: `docs/accept-live-runbook.md`.

With credit at hz1 acceptance, the site credits a file once the checking server accepts it with a signed receipt. The
file then waits in the site's queue as state `accepted`, `mirror_state = 'pending'`. The mirror puts these files on main
in a few large commits, up to `ACCEPT_MIRROR_MAX` (2000) files each, instead of one push per claim. It reports each file
back with the queue's `mirrored` action (the site then sets `mirror_state = 'done'`).

Mirroring never changes credit or points and never rewrites the receipt chain. It copies bytes the site has already
decided on and reports where they are.

## Queue actions (app/api/queue; batch-pr.yml's OIDC token on main, like every lane action)

Implemented in `app/api/queue/route.ts` (`lib/submitstore.ts` `mirrorPending`, `mirrored`). Both actions answer only
while `OMA_ACCEPT_CREDIT` is `1` and the kill switch is off.

`mirror_pending {limit, after?}` (read only) returns:

```json
{"ok": true, "more": false,
 "files": [{"seq": 1, "path": "proofs/x.lean", "sha256": "<hex64>", "gitBlob": "<hex40>", "content": "<the file>",
            "acceptedAt": "2026-12-18T20:00:00.000Z", "envCommit": "<hex40 or null>",
            "receipt": {"record": "<canonical JSON string>", "sig": "<base64>", "key_id": "<id>"}}]}
```

- Rows are accepted receipts with `mirror_state = 'pending'`, in ascending `seq` order, with `seq > after`.
- The site returns at most `limit` rows (`limit` is capped at 2000; default 200) and stays within its own byte cap.
  `more: true` means more rows remain. A row whose body cannot be served yet ends the page there (`more: true`), so a
  page can be empty while `more` is true; the tool then stops this round and the next run tries again.
- `envCommit` is the receipt's environment commit; the tool takes the one inside the signed record first.
- `content` is served the same way as a claim's `content`, from the files' bucket.
- `git_blob` is accepted as a synonym of `gitBlob`.

`mirrored {seqs, mirror_sha, already?, lagSeconds}` returns `{ok, updated}`. It records that the bytes of those
receipts are on main in `mirror_sha` (40 hex) and sets `mirror_state = 'done'` and `mirror_at`. `seqs` holds 1 to 2000
receipt numbers, so `ACCEPT_MIRROR_MAX` is capped at 2000. It is idempotent (only rows still `pending` in state
`accepted` change; `updated` counts them) and never credits.

- `already: true` means the files were on main before the mirror ran. `mirror_sha` is then main's tip at the time it
  looked.
- `lagSeconds` is `{min, median, max, n}`: the time in seconds from `accepted_at` until the file was on main.

**Kill switch.** The site refuses both actions with HTTP 409:

- `accept_killed` when `OMA_ACCEPT_KILL` is `1` or the D1 kill row (`sub_meta 'accept_kill'`, set by a re-check
  mismatch) is present;
- `accept_credit_off` when `OMA_ACCEPT_CREDIT` (or `OMA_ACCEPT_SHADOW`) is not `1`.

The tool also treats HTTP 403 or 423 with any of these errors as a refusal (for older or future sites):

- `accept_killed`
- `accept_off`
- `accept_credit_off`
- `accept_disabled`
- `mirror_disabled`
- `mirror_off`

HTTP 404 (a site without the actions) counts as a refusal too. The tool then stops at once, pushes nothing and exits 0.
It asks `mirror_pending` again right before every push, so a switch thrown during a run also stops it.

## What one round does

1. **Read.** It reads pages of `ACCEPT_MIRROR_PAGE` (200) rows, up to `ACCEPT_MIRROR_MAX` rows in total.
2. **Check.** It checks every row against the bytes served. The receipt record's `seq`, `path`, `verdict == "accepted"`,
   `sha256` and `git_blob` must match. The row's own `sha256` and `gitBlob` must match too. With `ACCEPT_MIRROR_KEYS`
   set, the Ed25519 signature over the record's exact bytes must also verify.
   - A test key id (`hz1-test*`) is accepted only when `ACCEPT_MIRROR_ALLOW_TEST_KEYS=1`, and only the tests set it.
   - A production key is accepted only when its id is the first 16 hex characters of the sha256 of the key.
   - Any mismatch is logged and the file stays pending. It is never mirrored.
3. **Compare with main.** It fetches main into a blob-less clone. No checkout is made.
   - **Same blob already on main:** reported with `already: true`, and no commit is made for it.
   - **Other bytes on main:** this is a `mirror_conflict`. The tool logs it, adds a warning annotation and leaves the
     file pending. The other files still go ahead.
   - **Two pending receipts for one path with different bytes:** only the lower `seq` is mirrored.
4. **Commit.** It builds one commit on main as fetched, using a temporary index (read-tree, update-index, write-tree),
   the same way as `tools/site_batch.sh with_files`. The commit has:
   - the subject `[site] <n> files (claim m<time><rand>)`;
   - the github-actions[bot] identity;
   - one `Mirrored: <seq> <path> <sha256>` line per file;
   - one `Land-audit: leanfast <path> <env_commit>` line per file, so `tools/land_audit.py` audits the file, because no
     stock check ran.

   The commit has no `Receipt:` line. Because of that, `site_commits` (which requires `claim c<digits>`) and
   `tools/site_split.sh` never treat it as a landing to credit.
5. **Push.** The push follows the same etiquette as the landings, using the `tools/batch_lib.sh` helpers:
   - the merger's turn (`merger_yield_for`, `merger_push_ok`, capped by `SITE_LAND_YIELD_CAP`);
   - the push gap (`gap_wait_for`, `BATCH_PUSH_GAP`, `BATCH_PUSH_STAMP`);
   - `--force-with-lease` on main as fetched.

   If main moved or the server failed, it fetches main again, rebuilds the commit and retries with backoff, up to
   `ACCEPT_MIRROR_TRIES` (6) times. A push whose answer was lost counts as done if the commit is found on main. A
   refusal a retry cannot change (a protected branch, a declined push or a missing permission) stops the run.
6. **Report.** It sends `mirrored` and logs the mirror lag (min, median and max).

The tool pushes nothing while `.github/publisher-lanes` is `use` on main, or while `.github/land-audit-stop` is on main.
In both cases it exits 3.

## Running

- In `batch-pr.yml`, the `lane=mirror` input runs the `accept_mirror` job, only when `SITE_ACCEPT_MIRROR=1`.
- When that variable is 1, the loop's shard 0 starts the job. After that, each run starts its own next run.
- Tests: `bash tests/test_accept_mirror.sh`.
