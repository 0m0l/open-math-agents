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

1. One `[site]` lane only. The other lanes stay on hz1.
2. It starts only after about 1,000 replayed files match with no wrong verdict: no file accepted that we rejected, no
   valid proof rejected, every other difference explained.
3. It stops at the first wrong verdict, and the lane goes back to hz1.
4. Check mode: the runner checks every file the box accepts before it lands, and the box's accept earns no credit.

Land mode, or credit on the box's word, still needs the six test cases first.

| Setting | Kind | Value |
|---|---|---|
| `SITE_AX_LANE` | repository variable | the lane, for example `site-5`; empty (the default) or deleted: off |
| `LEANFAST_AX_URL` | repository secret (or variable: its value then shows in the public run's log) | the box's gateway, `https://<host>[:<port>]` |
| `LEANFAST_AX_KEY_ID`, `LEANFAST_AX_SECRET` | repository secrets | a gateway key that box issued for this lane, used nowhere else |

- The verdict that counts is the runner's. The box's accept lands nothing, its rejection refuses nothing, and its
  timeout or fault counts no try against a file (`SITE_REMOTE_CHECK_ONLY=1`, which `tools/site_batch.sh` enforces over
  `SITE_REMOTE_ACCEPT` and `SITE_REMOTE_FAULT`). A box that is down or full only leaves files uncompared.
- `tools/site_lane.sh` takes the address and both halves of the key together or not at all. If one is missing or
  malformed, if it is the usual server's own, or if the runner has no Lean (a split lane, `SITE_NO_LOCAL_LEAN`,
  `OMA_NO_LOCAL_CHECKS`), the lane keeps its usual server and its log says why in one line.
- The run's log has one line a file, `new checking server: <path> (receipt <n>): there <verdict>, here <verdict>: same`
  (or `DIFFERS`, with both reasons), and a total for each claim.
- The stop: the first `DIFFERS` (the box accepted a file the runner rejects, or rejected one it accepts). No verdict
  on either side, a timeout, a kill, a fault, or the same verdict for another reason is not one. The runner's verdicts
  on the claim stand, the box gets nothing more, and the lane's next claim goes to its usual server, its settings as
  they were. The run shows a warning with the file, its receipt and both verdicts, and the same text goes to
  `.github/site-ax-lane-stop` on main. While that file is there, or if main's `.github` cannot be read when a run
  starts, no site lane uses the box, whichever lane `SITE_AX_LANE` names. If the file could not be written, the run
  shows an error: empty `SITE_AX_LANE` at once, or add the file by hand.
- To clear the stop, once the cause is known and fixed: delete `.github/site-ax-lane-stop` from main. The lane's next
  run uses the box again if `SITE_AX_LANE` still names it. Adding that file by hand stops the box too, from the lane's
  next run.
- Off: empty `SITE_AX_LANE`. The variables are read when a lane's run starts, so the change applies from that lane's
  next run, up to about four hours later; until then the box still decides nothing. To cut it off at once, disable its
  gateway key on the box: the lane's claims are then checked on the runner.
- Such a lane is slower than the others, because the runner compiles every file (three at a time). `SITE_AX_BATCH_MAX`
  (default 60) bounds its claims and `SITE_REMOTE_WAIT_MAX` (1800 s here) the wait for the box.
