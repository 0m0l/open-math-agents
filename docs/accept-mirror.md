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
            "claim": "<the claim credited>", "hzKeyId": "<id or null>", "hzSeq": 1712,
            "receipt": {"record": "<canonical JSON string>", "sig": "<base64>", "key_id": "<id>"}}]}
```

- Rows are accepted receipts with `mirror_state = 'pending'`, in ascending `seq` order, with `seq > after`.
- The site returns at most `limit` rows (`limit` is capped at 2000; default 200) and stays within its own byte cap.
  `more: true` means more rows remain. A row whose body cannot be served yet ends the page there (`more: true`), so a
  page can be empty while `more` is true; the tool then stops this round and the next run tries again.
- `envCommit` is the receipt's environment commit; the tool takes the one inside the signed record first.
- `content` is served the same way as a claim's `content`, from the files' bucket.
- `git_blob` is accepted as a synonym of `gitBlob`.
- `claim` is the claim the site credited the row for (`sub_accept.claim`); `hzKeyId` and `hzSeq` are the hz1 receipt id
  the accept bound to the row (`sub_accept.hz_key_id`, `hz_seq`, unique: one hz1 receipt credits at most one row). Added
  for the seq fix of 19 Dec 2026; a site that does not serve them leaves only rows whose record seq is their own seq
  mirrorable.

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

0. **Before anything.** With `SITE_ACCEPT_MIRROR=1`, the pinned keys are mandatory. Without `ACCEPT_MIRROR_KEYS`, or
   with no usable key in it, the tool exits 1 before any call to the site or GitHub (and the job's first step fails).
   - A key is taken only when its id is the first 16 hex characters of the sha256 of the raw key.
   - A test key id (`hz1-test*`, or any id containing `test`) is never taken. There is no switch for test keys.
1. **Read.** It reads pages of `ACCEPT_MIRROR_PAGE` (200) rows after a cursor, up to `ACCEPT_MIRROR_MAX` rows
   (2000 at most, the most `mirrored` takes) and `ACCEPT_MIRROR_MB` (64) MB of content. A first row over the byte cap is
   taken alone.
   - The cursor (`$BC/mirror.cursor`, kept for the whole job) moves past every row read, stuck ones included, so rows
     that stay pending (mismatches, conflicts) never starve the later ones. It goes back to 0 at the end of the queue,
     so stuck rows are looked at again once per pass. A run goes back to 0 at most once, and only when it started past
     the first row, so rows stuck at the head of the queue are read once a run, not every other round.
   - The cursor is saved only once the round is done. A round that the run's deadline (`ACCEPT_MIRROR_DEADLINE`)
     stops before its push (the deadline itself, a push gap that runs past it, or less than 60 s left for the site's
   check before the push) ends the run and keeps the cursor,
     so the next pass reads those rows again; so does a round that fails or is stopped.
   - The byte cap reached at the first row of a later page takes nothing of that page and keeps the cursor past the
     rows read (it never goes back to 0 there).
   - An empty page with `more: true` (a row the site cannot serve yet) ends the round and keeps the cursor.
2. **Check.** It checks every row against the bytes served. The receipt record's `seq`, `path`, `verdict == "accepted"`,
   `sha256` and `git_blob` must match. The row's own `sha256` and `gitBlob` must match too. The Ed25519 signature over
   the record's exact bytes must verify under a pinned key.
   - **The seq (fix of 19 Dec 2026).** hz1 signs its OWN result counter as `seq`, never the site's receipt number
     (`lib/hzreceipt.ts` `sameClaimBatch`, `docs/accept-at-hz1.md`). A record whose `seq` is not the row's is taken
     only when its `client_batch_id` is `<claim>-r<round>-p<part>` (site lanes) or `<claim>-p<part>` (accept lane) for
     the row's `claim`, and, when the site serves `hzKeyId`/`hzSeq`, the record's `key_id` and `seq` are exactly those.
   - **One hz1 receipt, one row** (the site's `receipt_reused`): a second row of a round carrying the same record
     `key_id` and `seq` is logged `receipt_reused` and left pending.
   - The Land-audit commit is the record's `snapshot_commit // env_commit` (then the row's `envCommit`). It must be 40
     hex. Otherwise the row is skipped, so no commitless `Land-audit:` line can trip a false land-audit stop.
   - The fields are read with a `\x1f` separator and a closing `END` field: an empty or missing field (a null record,
     an empty path) never shifts the others.
   - Any mismatch is logged and the file stays pending. It is never mirrored.
3. **Compare with main.** It fetches main into a blob-less clone, 500 commits deep (`--depth=500` on every fetch: a
   merge of a pull request that forked before the clone's boundary would otherwise bring that branch's whole history).
   No checkout is made, and no blob of main's is ever read. The comparison and the commit are made once per commit of
   main: the waits for the merger's turn and the push gap fetch again and reuse them while main has not moved.
   - **Same blob already on main:** reported with `already: true`, and no commit is made for it.
   - **Other bytes on main:** this is a `mirror_conflict`. The tool logs it, adds a warning annotation with the commit
     that set main's bytes, and leaves the file pending. It is not looked at again in this job (`$BC/mirror.skip`). The
     other files still go ahead. Looking up that commit shares one budget for the whole run, `ACCEPT_MIRROR_ORIGIN_S`
     (120 s; each look at most 60 s, never past the deadline); once it is spent, the conflicts left are still noted and
     warned about, with "not looked up".
   - **Main's bytes came from a merged pull request** (for example a shorter proof accepted over a PR-merged one): a
     `mirror_conflict_pr_merged`, with the pull request's number. The site's path barrier should have refused that
     accept. That barrier (merged PRs stay a path barrier until main_sync passes the merge) is live P1-2 of the
     shadow-accept review, fixed site-side on `claude/shadow-accept-r2`. Until then, these rows need the site's
     decision; the mirror never retries them in the job.
   - **Two pending receipts for one path with different bytes:** only the lower `seq` is mirrored.
4. **Commit.** It builds one commit on main as fetched, using a temporary index (read-tree, update-index,
   `write-tree --missing-ok`, every step with `GIT_NO_LAZY_FETCH=1`, as `tools/batch_lib.sh`). Without `--missing-ok`,
   write-tree fetched each of main's ~156k existing blobs one at a time. The commit has:
   - the subject `[site] <n> files (claim m<time><rand>)`;
   - the github-actions[bot] identity;
   - one `Mirrored: <seq> <path> <sha256>` line per file;
   - one `Land-audit: leanfast <path> <commit>` line per file, so `tools/land_audit.py` audits the file, because no
     stock check ran.

   The commit has no `Receipt:` line. Because of that, `site_commits` (which requires `claim c<digits>`) and
   `tools/site_split.sh` never treat it as a landing to credit.
5. **Push.** The push follows the same etiquette as the landings, using the `tools/batch_lib.sh` helpers:
   - the merger's turn: `merger_yield_for` first, then `merger_push_ok` again after the site's kill-switch check (which
     can take minutes), and the push's timeout from it. Every wait for the merger (both checks) is capped together at
     `SITE_LAND_YIELD_CAP` (600) seconds from the first, or 90 waits; past that it pushes as outside any turn;
   - the push gap (`gap_wait_for`, `BATCH_PUSH_GAP`, `BATCH_PUSH_STAMP`);
   - `--force-with-lease` on main as fetched.

   If main moved or the server failed, it fetches main again, rebuilds the commit and retries with backoff, up to
   `ACCEPT_MIRROR_TRIES` (6) times. A push whose answer was lost counts as done if the commit is found on main. A
   refusal a retry cannot change (a protected branch, a declined push or a missing permission) stops the run. Nothing
   of a round (its files, a lost push) is carried into the next round.
6. **Report.** It sends `mirrored` and logs the mirror lag (min, median and max). If a report fails, the files are on
   main: the tool adds a warning, sets the cursor back to 0, runs no more rounds and exits 5. The next pass finds them
   on main and reports them with `already: true`.

The tool pushes nothing while `.github/publisher-lanes` is `use` on main, or while `.github/land-audit-stop` is on main.
In both cases it exits 3. It reads both right after each fetch of main, and first at the start of each round: while one
is on, it reads no row of the queue, checks no signature and plans nothing. A switch edited on main after the job started (its blob in neither the clone nor the job's
checkout) is fetched once; if that fails, the tool pushes nothing (fail closed).

The mirror's own off switch mid-run: `SITE_ACCEPT_MIRROR` is read once, at the job's start, so `0` does not reach a
running job. After every fetch of main the tool also reads `.github/accept-mirror-stop` on main: present, it stops at
once with exit 6 (nothing more pushed, the cursor kept), and the job ends with `off=1` and does not start itself again.
It also reads the repository variable again (`gh api .../actions/variables/SITE_ACCEPT_MIRROR`, at most once a minute):
a value read that is not `1` stops it the same way; a read that fails is logged once and ignored (the stop file is the
reliable switch).

## Running

- In `batch-pr.yml`, the `lane=mirror` input runs the `accept_mirror` job, only when `SITE_ACCEPT_MIRROR=1`.
- The repository variable `ACCEPT_MIRROR_KEYS` (hz1's production public keys, `{key_id: base64}`) must be set, or the
  job fails at its first step.
- The clone is `--depth 500`, blob-less, capped at 7 minutes and tried once more, and every fetch of main is
  `--depth=500` too. Nothing reads older history: the merger's turn reads main's last 200 first-parent commits and the
  push gap its last hour, always within 500 of main's tip, so nothing is deepened.
- Inside a run, the tool is called every 5 minutes. Exit 3 (a switch) and exit 5 (a failed report) wait the same 5
  minutes as exit 0, so the job never restarts (and clones) in a tight loop.
- When that variable is 1, the loop's shard 0 starts the job. After that, each run starts its own next run.
- Tests: `bash tests/test_accept_mirror.sh`.
