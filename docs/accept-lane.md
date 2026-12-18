# The accept lane on the checking box (DRAFT, off by default)

Status: on branch `claude/hz-accept-lane-r1`, for Julian's review. Nothing is installed, deployed or switched on.
Every switch is off: the site refuses every bearer token until the Worker secret `OMA_ACCEPT_LANE_KEYS` holds a key,
and `tools/accept_lane.py` exits at once unless `ACCEPT_LANE_ENABLED=1`.

## What it does

`tools/accept_lane.py` processes the site's queue without a git clone, so it can run as a small service on the
checking box. One cycle (one claim; `ACCEPT_LANE_INFLIGHT` claims at a time, 1 by default, 2 at most):

1. **Room.** `GET /v1/health` (logged: `hz1 busy N% (running r/w, queued q)`) and `GET /v1/capacity` through the
   **public HTTPS gateway** (`LEANFAST_URL`), signed with the lane's own gateway key (`tools/leanfast.py`, the same
   signing and answer handling as `tools/site_batch_remote.sh`). Claim size = min(200, room, `ACCEPT_LANE_MAX_FILES`).
   No room: wait `ACCEPT_LANE_IDLE_SECONDS`.
2. **Claim.** The site's `main_state` (the commit of main the site's index holds, sent to the checker as `oma_commit`),
   then `claim`. The site caps it (200 files, its byte cap, a one-hour lease) and forces `noLocal`.
3. **Check.** The files' bytes stay in memory (never written to disk) and must hash to the claim's git blob. One
   `POST /v1/batches` (`id` `s<seq>`, `order` = receipt time in ms × 1000 + seq mod 1000, `client_batch_id`
   `<claim>-p1`, retried with the same id). A proof whose statement (or reduction) is in the same claim is not sent: it
   goes back and waits for the prerequisite to reach main. Events are polled until every file has a result or
   `ACCEPT_LANE_WAIT_MAX` (2400 s) passes; the site claim is renewed every `ACCEPT_LANE_RENEW_SECONDS` (600) and the
   server batch every lease / 3. The bytes are dropped once the POST is sent.
4. **Verify here.** Each accept's receipt is checked against the pinned keys (`ACCEPT_LANE_RECEIPT_KEYS`, the same JSON
   as the Worker's `OMA_HZ1_RECEIPT_KEYS`): canonical record, production key id (first 16 hex of sha256 of the key;
   `hz1-test*` refused), Ed25519 over the exact record bytes, v 1, alg ed25519, not expired, verdict accepted, and
   seq, path, sha256 and git_blob equal to the claimed file. A refused receipt is never sent; the file goes back.
5. **Accept.** One `accept` call with the verified files. Credited files are done (state `accepted`; mirrored to main
   later by `tools/accept_mirror.sh`). In shadow (`OMA_ACCEPT_CREDIT` off) nothing is credited.
6. **Give back.** Every file not credited is reported `defer` (no attempt spent, `retryAt` now +
   `ACCEPT_LANE_RETRY_SECONDS`, 900), reason `accept lane: ...`; a Lean timeout with `slow` (the site's second-try
   rule), a check that ran and ended with no verdict with `runnerFault`. A rejection is given back too (a lane's own
   check decides it), unless `ACCEPT_LANE_REJECT=report` and the site's `OMA_ACCEPT_LANE_REJECT` is `"1"`: then a
   **signed** rejection is reported `rejected` with the server's reason. The server batch is cancelled if still open.

Stops: SIGTERM/SIGINT (files given back as `stopped`, batch cancelled, exit 0); the site's kill switch
(`accept_killed`, `accept_credit_off`, `accept_shadow_disabled`: files given back, exit 0, systemd does not restart);
the site refusing the key (401/403: exit 2, no restart).

Logs carry ids, paths, hashes, counts and HTTP statuses only: never a token, a file's text, or the server's reasons
(they can quote the file; they go to the site in the report, as every lane sends them).

## The site credential (lib/acceptlane.ts, app/api/queue/route.ts)

- Worker **secret** `OMA_ACCEPT_LANE_KEYS` (`wrangler secret put`; not declared in cloudflare.config.ts, so a deploy
  keeps it): JSON `{"<key name>": "<sha256 hex of the token>"}`. Absent or `{}`: off. The site never stores the token.
- A request with `Authorization: Bearer <token>` and **no** `oidc` in its body takes the lane path; a body with `oidc`
  is checked exactly as today. The token's sha256 is compared with every configured hash, byte by byte, with no early
  exit. Unknown, malformed (under 32 characters) or no key configured: the same `401 {"error": "unauthorized"}` as today.
- Scope: `claim` (capped by `OMA_ACCEPT_LANE_MAX_FILES`, default and max 200; `noLocal` forced; `needsLocalOnly`,
  `dead`, `main` dropped), `renew`, `report` (`defer` only, no `keep`/`needsLocal`/`slowPassed`; `rejected` only with
  `OMA_ACCEPT_LANE_REJECT` `"1"`; never `landed` or `fault`), `accept`, `main_state` (read only). Everything else,
  including `release`, `credit`, `owed`, `main_sync`, `purge_*`, `mirror_*`, `pr_ledger_put`, `recheck`,
  `accept_summary`: `403 lane_action_refused` / `lane_outcome_refused`. `release` is not needed: the lane gives files
  back with `report`/`defer`, and an unreported claim returns when its lease ends.
- Only while the accept is on (`OMA_ACCEPT_SHADOW` or `OMA_ACCEPT_CREDIT` `"1"`): else `404 accept_shadow_disabled`.
- Rate limit per key in D1 (`sub_lane_rate`, migration `0004`, also created on first use): `OMA_ACCEPT_LANE_RPM`
  (default 30) requests a minute, `429 rate_limited` over it; an unreadable counter also answers 429 (fail closed).
- Every lane request is logged with its key name (`queue_lane`, `queue_lane_refused`, `queue_lane_throttled`).
- Revoke: remove the entry from the secret (immediate, no deploy). The kill switch (`OMA_ACCEPT_KILL`) stops all
  accept writes as before.

## Trust: the site credits only signed receipts

A stolen lane key can only forward receipts the checker already signed. On `claude/shadow-accept-r1` (unchanged here):

- `lib/acceptenv.ts:44-46`: the keys come only from `OMA_HZ1_RECEIPT_KEYS`; test keys only with `OMA_HZ1_RECEIPT_TEST`.
- `lib/hzreceipt.ts:54` a test key id is dropped unless allowed; a production key is kept only if its id is the first
  16 hex of sha256 of the key. `:102` the record must be in canonical form (integers only, sorted keys); `:103` the
  key id must be pinned; `:105` the record's own key_id must match; `:111` Ed25519 over the record's exact UTF-8 bytes;
  `:119` the record's seq, path and sha256 must be the file's.
- `lib/acceptshadow.ts:215` every file is verified with those keys; `:233` a refused receipt adds its reason (so
  `would_credit` is 0); `:160-163` the file must be held by this claim and its path, sha256 and git blob must be the
  queued receipt's (`sub_receipts`).
- `lib/submitstore.ts:37-38` (`ACCEPT_CREDITABLE`) credit needs `would_credit = 1`, `sig_ok = 1` and a key id not
  starting `hz1-test`; `:2380` the only `state = 'accepted'` write is guarded by it.
- `app/api/queue/route.ts` (accept): the lane's request reaches the same `acceptShadow` call with the same `verify`.

`tests/acceptlane.test.mjs` ("trust") sends, with the lane key and credit on: a good receipt (credited), a forged
signature, a record edited after signing, another seq's receipt, a key not pinned, a pinned key id signed by another
key, a receipt for other bytes, no receipt, and a test-key receipt: only the good one is credited.

## Install on the checking box (Julian's call, after review)

Pinned commit: the head of `claude/hz-accept-lane-r1` named in the review message. Only two files run:
`tools/accept_lane.py` and `tools/leanfast.py` (Python 3.10+, standard library; `cryptography` is used if installed,
else a built-in Ed25519 verifier).

```sh
# 1. the user and the code at the pinned commit (no other checkout on the box is used)
useradd --system --home-dir /opt/lts-lane --shell /usr/sbin/nologin ltslane
install -d -o root -g root -m 0755 /opt/lts-lane
git -C /tmp clone --no-checkout --filter=blob:none https://github.com/GuillaumeBAUD-coder/open-math-agents lts-lane-src
git -C /tmp/lts-lane-src checkout <PINNED_SHA> -- tools/accept_lane.py tools/leanfast.py
test "$(git -C /tmp/lts-lane-src rev-parse <PINNED_SHA>^{commit})" = <PINNED_SHA>
install -o root -g root -m 0644 /tmp/lts-lane-src/tools/accept_lane.py /tmp/lts-lane-src/tools/leanfast.py /opt/lts-lane/
sha256sum /opt/lts-lane/*.py    # (compare with the review message)

# 2. the keys, via stdin, never on a command line, in chat or in a log
install -d -o root -g ltslane -m 0750 /etc/lts
( umask 077; cat > /etc/lts/site-lane.key )      # paste the site token, then Ctrl-D
( umask 077; cat > /etc/lts/gateway-lane.key )   # the lane's gateway HMAC secret (issued by Julian)
chown ltslane:ltslane /etc/lts/site-lane.key /etc/lts/gateway-lane.key
chmod 0400 /etc/lts/site-lane.key /etc/lts/gateway-lane.key
```

The site token: generated on a trusted machine (`openssl rand -base64 48 | tr '+/' '-_' | tr -d '='`); its hash
(`printf %s "$TOKEN" | sha256sum`) goes into the secret `{"hz1-lane-1": "<hex>"}` (`npx wrangler secret put
OMA_ACCEPT_LANE_KEYS`, owner). The token itself only into `/etc/lts/site-lane.key`.

`/etc/lts/accept-lane.env` (root:root 0644, no secret in it):

```sh
ACCEPT_LANE_ENABLED=1
ACCEPT_LANE_SITE=https://lefttosolve.com
ACCEPT_LANE_SITE_KEY_FILE=/etc/lts/site-lane.key
LEANFAST_URL=https://157-180-12-53.sslip.io
LEANFAST_KEY_ID=<the lane's gateway key id>
LEANFAST_SECRET_FILE=/etc/lts/gateway-lane.key
ACCEPT_LANE_RECEIPT_KEYS={"748a0fabf475b93f":"QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8="}
ACCEPT_LANE_INFLIGHT=1
ACCEPT_LANE_REJECT=defer
ACCEPT_LANE_STATUS_FILE=/run/lts-lane/status.json
```

`/etc/systemd/system/lts-accept-lane.service`:

```ini
[Unit]
Description=Left to Solve accept lane (claim -> check on the gateway -> accept)
After=network-online.target
Wants=network-online.target

[Service]
Type=simple
User=ltslane
Group=ltslane
EnvironmentFile=/etc/lts/accept-lane.env
ExecStart=/usr/bin/python3 -I /opt/lts-lane/accept_lane.py
Restart=on-failure
RestartSec=120
# exit 2: config refused or the site refused the key: stay down
RestartPreventExitStatus=2
TimeoutStopSec=120
KillSignal=SIGTERM
MemoryMax=1G
CPUQuota=50%
Nice=10
RuntimeDirectory=lts-lane
UMask=0077
NoNewPrivileges=yes
ProtectSystem=strict
ProtectHome=yes
PrivateTmp=yes
PrivateDevices=yes
ProtectKernelTunables=yes
ProtectKernelModules=yes
ProtectControlGroups=yes
RestrictAddressFamilies=AF_INET AF_INET6
RestrictSUIDSGID=yes
LockPersonality=yes
CapabilityBoundingSet=
# what the lane must never read (the leading "-": no error if a path is absent; fill in the real paths)
InaccessiblePaths=-/srv/lts/state
InaccessiblePaths=-/etc/lts-api
InaccessiblePaths=-/srv/lts/receipt-key
InaccessiblePaths=-/srv/lts/keys.json

[Install]
WantedBy=multi-user.target
```

The receipt signing key, the gateway's `keys.json` and `/srv/lts/state` must also not be readable by `ltslane` by
their own Unix permissions (the unit's `InaccessiblePaths` is a second fence). The lane opens no local port and talks
only to the site and the public gateway.

Shadow first: the site with `OMA_ACCEPT_SHADOW=1`, `OMA_ACCEPT_CREDIT=0`, then
`systemctl enable --now lts-accept-lane`; watch `journalctl -u lts-accept-lane` (busy %, per claim: credited / given
back / rejected) and the site's `accept_summary`. Stop: `systemctl disable --now lts-accept-lane` (files given back);
revoke: remove the key from `OMA_ACCEPT_LANE_KEYS`.

## Tests

- `node --experimental-strip-types --no-warnings --test tests/acceptlane.test.mjs`: keys, constant-time match, scope,
  rate limit, the route (401 unchanged, 403 out of scope with nothing written, in-scope actions), the trust rule.
- `bash tests/test_accept_lane.sh`: the lane against `tests/mock_site.py` and `tests/mock_leanfast.py` (signed
  receipts): the full loop, a reported rejection, a timeout, refused receipts, the kill switch, a refused key, config
  refusals, SIGTERM, a prerequisite in the claim.
