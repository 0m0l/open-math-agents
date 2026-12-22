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
