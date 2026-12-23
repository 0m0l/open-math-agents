# Checking boxes next to hz1

Each checking box (hz1 today; hz2 and later boxes) runs the same leanfast kit behind its own HTTPS gateway, with its own
gateway keys (HMAC, one per client) and its own Ed25519 receipt key. No key leaves its box: only the receipt key's PUBLIC
half is ever committed. A client talks to one box, chosen by its URL variable; its gateway key must be that box's own.

## Receipt keys (public)

`tools/receipt_keys.json` lists every box's public receipt key, as a JSON map `key_id -> base64 raw Ed25519 public
key`, the format of `OMA_HZ1_RECEIPT_KEYS`. A production key's id is the first 16 hex digits of sha256 of the raw
32-byte key, so two boxes never share an id; an entry whose id does not match its key is ignored. A receipt is taken
only under the key its own `key_id` names, and only when the record names that same key: a receipt under an id that is
not listed is refused (`unknown_key`), a signature that does not check under the named key is refused (`bad_sig`).

| Verifier | Keys it pins |
|---|---|
| The site Worker (`lib/hzreceipt.ts`, credit at acceptance) | `OMA_HZ1_RECEIPT_KEYS` in `cloudflare.config.ts`; `tests/hzreceipt.test.mjs` requires it to be exactly `tools/receipt_keys.json` |
| The merger (`tools/merger_hz1.py`, via `tools/merger_hz1.sh`) | `MERGER_HZ1_RECEIPT_KEYS` when set, else `tools/receipt_keys.json` on the merger's main, else hz1's key alone |
| The accept lane (`tools/accept_lane.py`, on a box) | `ACCEPT_LANE_RECEIPT_KEYS` when set (`{}` pins none), else `tools/receipt_keys.json` beside it |

The batch checker (`[batch]`, `tools/batch_check.sh`) and the site lanes (`tools/site_batch_remote.sh`) verify no
receipt themselves: they read the box's answer over HTTPS with their gateway key, and the site lanes pass each receipt
on to the Worker, which checks it as above.

Adding a box's key: one line in `tools/receipt_keys.json` and the same entry in `OMA_HZ1_RECEIPT_KEYS` in
`cloudflare.config.ts` (the owner's decision, as for hz1's key). Take the public key from the box's
`GET /v1/receipt-key` and check its id. Remove a key the same way.

## Which box each client uses

| Client | URL (repository variable) | Gateway key (repository secrets) |
|---|---|---|
| The merger (`backlog.yml`) | `LEANFAST_MERGER_URL`, else `LEANFAST_URL`, else hz1 | `LTS_MERGER_KEY` (lts-merger-1) |
| `[batch]` check lane (`batch-check.yml`, `BATCH_REMOTE=1`) | `LEANFAST_BATCHCHECK_URL`, else `LEANFAST_URL` | `LEANFAST_BATCHCHECK_KEY_ID`, `LEANFAST_BATCHCHECK_SECRET` |
| The site lanes (`batch-pr.yml` and `rented-lane.yml`) | `LEANFAST_SITE_URL`, else `LEANFAST_URL` | `LEANFAST_KEY_ID`/`LEANFAST_SECRET` (hosted jobs), `LEANFAST_SITELANE_KEY_ID`/`LEANFAST_SITELANE_SECRET` (rented runner) |
| The accept lane (systemd on a box) | `LEANFAST_URL` in its unit | `LEANFAST_KEY_ID`, `LEANFAST_SECRET_FILE` in its unit |

With none of the new variables set, every client uses `LEANFAST_URL` as before. The site lanes' jobs share one variable
because the land job reads the rented runner's batches through the server's read grant: both keys, and the grant, must
be on the same box. Moving a client to another box: set its URL variable AND replace its key secret(s) with the ones
that box issued for it, in the same change; a key the box does not know is refused (401), never sent elsewhere.

## A new box on one site lane (check only)

A new box is tried on live files without deciding anything: one site lane sends its files there, and the runner checks
every one of them again with Lean. The limits of this stage (Julian, 22 December):

1. One `[site]` lane only, one run at a time. The other lanes stay on hz1.
2. It starts only after about 1,000 replayed files match with no wrong verdict: no file accepted that we rejected, no
   valid proof rejected, every other difference explained. The summary in `.github/site-ax-replay` (below) says so.
3. It stops at the first wrong verdict, and the lane goes back to hz1.
4. Check mode: the runner checks every file the box accepts before it lands, and the box's accept earns no credit.

Land mode, or credit on the box's word, still needs the six test cases first.

| Setting | Kind | Value |
|---|---|---|
| `SITE_AX_LANE` | repository variable | the lane, for example `site-5`; empty (the default) or deleted: off |
| `LEANFAST_AX_URL` | repository secret, never a variable (a variable's value shows in the public run's log) | the box's gateway, `https://<host>[:<port>]` |
| `LEANFAST_AX_KEY_ID`, `LEANFAST_AX_SECRET` | repository secrets | a gateway key that box issued for this lane, used nowhere else |
| `.github/site-ax-replay` | file on main, by pull request | the replay's summary: the four lines below |

`.github/site-ax-replay` holds these four lines and nothing else (example numbers):

```
files=5000
wrong=0
rerun_alone=12
date=2026-12-22
```

`files`: how many already decided files the box replayed, 1000 at least. `wrong`: how many it accepted that we had
rejected, or rejected that we had accepted; only `0` is taken. `rerun_alone`: how many were run again alone after a memory
limit. `date`: the day the replay ended (UTC). Absent, or in any other form: no lane uses the box. Replace it after a
new replay when the box or its checker changes.

- The verdict that counts is the runner's. The box's accept lands nothing, its rejection refuses nothing, and its
  timeout or fault counts no try against a file (`SITE_REMOTE_CHECK_ONLY=1`, which `tools/site_batch.sh` enforces over
  `SITE_REMOTE_ACCEPT` and `SITE_REMOTE_FAULT`). A box that is down or full only leaves files uncompared.
  If it is down, the runner checks every file of the lane itself, for as long as that lasts; each such claim says so once
  (`NEW CHECKING SERVER DOWN`). Empty `SITE_AX_LANE` to give the lane its usual server back.
- `tools/site_lane.sh` takes the address and both halves of the key together or not at all. If one is missing or
  malformed, if it is the usual server's own, or if the runner has no Lean (a split lane, `SITE_NO_LOCAL_LEAN`,
  `OMA_NO_LOCAL_CHECKS`), the lane keeps its usual server and its log says why in one line.
- The run's log has one line a file, `new checking server: <path> (receipt <n>): there <verdict>, here <verdict>: same`
  (or `DIFFERS`, with both reasons), and a total for each claim. A file the runner had no time to check goes back to the
  queue and shows as `not checked here`. A rejection here by a rule of the landing (already on main, already proved) is
  not compared: it depends on main at that moment, not on the box.
- Before every claim the lane reads `.github` on main again (one REST request, three tries, no git fetch). The claim
  goes to the box only if the stop is not there and the replay's summary is. If GitHub cannot say, that claim goes to
  the usual server and the next one asks again.
- One run at a time: the job of the lane `SITE_AX_LANE` names is alone in the concurrency group `site-ax`, and before
  its first file it makes the tag `oma-site-ax/in-use`, which GitHub makes once only. The tag is taken away at the
  run's end, also when the run is cancelled, once no stop is left to write. If the tag is there, no other run uses the
  box. So a stop that could not be written, or a runner that died, leaves the box unused.
- If `SITE_AX_LANE` names a lane that does not run (past `SITE_LANE_COUNT`, a typing error, or no run of it going or
  queued), or if GitHub does not list the runs, the loop's run has a red job, `ax_lane`. It asks for about 8 minutes
  first. Nothing depends on that job: the loop and the other lanes go on. The job is red at once while the site lane
  split is on: a split lane keeps its usual server. It counts a run of the lane that started before `SITE_AX_LANE` was
  set, which uses the usual server to its end (up to about 3 hours), and a dead run that GitHub still lists as queued.
- To move the lane: empty `SITE_AX_LANE`, wait for the old lane's run to end, then name the new one. A new lane named
  while the old one's run goes on waits for its end and checks nothing meanwhile.
- The stop: the first `DIFFERS` (the box accepted a file the runner rejects, or rejected one it accepts), or the third
  file in one run whose verdict from the box the runner could not check (a fault, a time limit or a kill here; the same
  file twice counts once). A box that rejects a file as already proved while the runner accepts it `DIFFERS` too: that
  stops the box, also when only its copy of main was a few minutes apart from the runner's. One or two of
  those only show a warning, because a GitHub 429 or a slow proof on the runner is no fault of the box; none of those
  files lands on the box's word. No verdict from the box is not a stop. The runner's verdicts on the claim stand, the
  box gets nothing more, and the lane's next claim goes to its usual server, its settings as they were. The run shows
  a warning with the file, its receipt and both sides, and the same text goes to `.github/site-ax-lane-stop` on main.
- To clear a stop, once the cause is known and fixed: delete `.github/site-ax-lane-stop` from main, and the tag
  `oma-site-ax/in-use` if it is there and the run its message names has ended (`git push origin
  :refs/tags/oma-site-ax/in-use`). The lane's next run uses the box again if `SITE_AX_LANE` still names it.
- Off: empty `SITE_AX_LANE`. The variables are read when a lane's run starts, so the change applies from that lane's
  next run, up to about four hours later; until then the box still decides nothing. To cut it off sooner, add
  `.github/site-ax-lane-stop` to main with any text (from the next claim), or disable its gateway key on the box (at
  once: the lane's claims are then checked on the runner).
- Such a lane is slower than the others, because the runner compiles every file (three at a time). `SITE_AX_BATCH_MAX`
  (default 60) bounds its claims and `SITE_REMOTE_WAIT_MAX` (1800 s here) the wait for the box.
