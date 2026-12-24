# Tier 1: main snapshots for `[batch]`

On hz1, a systemd timer publishes to the separate Cloudflare R2 bucket
`oma-mirror`. The bucket and its public custom domain already exist. Set the
repository variable `OMA_MIRROR_URL=https://mirror.lefttosolve.com`, containing
`manifest.json`, `base/<sha256>.bundle`, and `inc/<from12>-<to12>.bundle`.
A path prefix is also supported; public reads use the configured custom domain.
Unset the variable to
restore the previous checkout, cache and GitHub clone path. This changes only the `batch` job in `batch-pr.yml`;
GitHub remains the origin and landing destination. Existing non-fast-forward push
refusals and landing checks are unchanged.

`mirror_snapshot.sh --base` builds a full main bundle rarely, outside the hz1
timer. Supply `OMA_MIRROR_BASE_REPO` pointing to a dedicated local clone and a
separate `OMA_MIRROR_STATE` directory. The manual/weekly `mirror-base.yml` job
initializes an empty job-local repository at `/mnt/oma/ws`. The producer performs
one full fetch through its 60-minute jittered retry loop, using `GITHUB_TOKEN`
with `contents: read` and temporary private authentication.
An explicitly supplied blobless clone is still hydrated with one unfiltered refetch;
full bundle verification and fsck run in the base job, never in the hz1 timer.
Base staging uses `/mnt/oma/mirror-base-state`.
The workflow takes the four `OMA_MIRROR_R2_*` write credentials from Actions
secrets through the environment. It does not save the hydrated clone back to the
blobless WS cache.

The hz1 timer runs `--incremental` (also the script's default) every 15 minutes.
Before enabling it, run `--seed` manually after a base is published. Under the
same state lock, seed downloads and verifies the published base and ordered
chain into `/var/lib/oma-mirror/incremental.git`, never using hz1's live `oma.git`.
It publishes nothing and makes no GitHub fetch. Seed has a 10,780-second slot
(10,790-second outer timeout), with no Git pack memory caps; use the transient
unit below without the timer service's CPU/memory limits. An existing valid
private repository is retained. `--incremental` refuses a missing repository
with `run --seed first`; it cannot seed inside its 880-second slot.

Each tick fetches main alone and builds one cumulative
`git bundle create … <published_base_tip>..refs/heads/main`. The manifest is the
base plus at most one cumulative link, even after 96 daily ticks. An unchanged
main only refreshes the manifest; an old multi-link chain is compacted on its
next successful tick. New packs are explicitly unpacked using local alternates:
`bundle verify` checks prerequisites and `bundle unbundle` checks pack/delta
integrity, not full object fsck. An absent base fails closed: publish a base
before seeding or enabling the timer. The separate base workflow remains weekly.

Producer R2 downloads retry twice with a five-second delay within the remaining
run budget. Seeding checks each bundle's size and SHA-256 before importing it.
The already verified base is imported without another full object fsck;
incremental imports retain object checks. Timer runs cap Git's packed-object
mapping and delta cache at 256 MiB and 64 MiB, with one packing thread. Seed
downloads are removed after each import. On startup, after taking the state lock,
abandoned `publish.*` directories (including credentials and partial seeds left
by SIGKILL/OOM) are removed. A failed seed can be retried with the same hand command.
The private repo currently has no pack rotation; adding bounded maintenance
requires measuring its cost within the timer's resource and runtime limits.

The `manifest.json` schema is exactly:

```text
{
  base: {url, sha256, tip, size},
  chain: [{from, to, url, sha256, size}],
  fetched_at,
  failures,
  created_at
}
```

`chain` is ordered and may be empty. The producer writes at most one link, from
`base.tip` to current main; readers also validate legacy multi-link manifests.
The current tip is `chain[-1].to` when the
chain is nonempty, otherwise `base.tip`; there is no separate `tip_sha` or
`version` field. `tip`, `from`, and `to` are lowercase 40-character Git commit
IDs; `sha256` is the lowercase 64-character bundle checksum. `size` is a positive
integer byte count (at most 100 GiB), and `failures` is a nonnegative integer
count of consecutive failed producer runs. Timestamps use UTC
`YYYY-MM-DDTHH:MM:SSZ` strings.

Every `url` is a path relative to `OMA_MIRROR_URL`, including any configured path
prefix: the base must be exactly `base/<sha256>.bundle`; each chain entry must be
exactly `inc/<from12>-<to12>.bundle`, using the first 12 characters of its `from`
and `to` commit IDs. The consumer validates the entire manifest before fetching
bundles, rejecting absolute URLs, `..`, and any path that does not match its
entry's expected pattern. It appends each validated path to
`${OMA_MIRROR_URL%/}/` and never follows redirects, so manifest data cannot send
downloads elsewhere.

Both timestamps describe the last successful refresh;
base age can exceed six hours as long as the chain is refreshed. Every link must
start at the preceding tip. Immutable bundles are uploaded first, then the manifest
is conditionally replaced using its R2 ETag (a shared lock and compare-and-swap
for the path store). Incremental keys are write-once: R2 PUTs use
`If-None-Match: *`, and the path store atomically links staged files without
clobbering an existing destination. On conflict, the producer downloads and
verifies the existing bundle, checks any published checksum/size, and reuses its
metadata. Prerequisites must belong to the starting history, and the downloaded
pack must contain all required new objects without relying on local alternates.
Different packings of the same range never replace published bytes.
Competing publishers cannot replace a newer publication. After the expensive base
upload, the base job reloads the latest manifest and, when needed, adds a small
bridge bundle to fresh main so timer ticks during the build are preserved.
The candidate base must descend from (or equal) the reloaded published base tip.
Definite manifest CAS conflicts retry this reload/bridge/publication sequence up
to three attempts, reusing the uploaded base. Ambiguous failures are not retried.
Failures preserve both timestamps and the published chain; the failure count is
updated only by incremental runs if the manifest has not changed, and never after
an ambiguous PUT. Failed ephemeral base jobs leave the entire manifest unchanged.
Manifest writes never use curl transport retries: both HTTP 409 and 412 are
explicit CAS rejections; ambiguous errors leave publication/pruning for a later run.

R2 objects larger than 512 MiB use S3 multipart via signed curl requests:
CreateMultipartUpload, 64 MiB UploadPart requests, then CompleteMultipartUpload
with the collected ETags. Each part has up to three attempts with 5/10-second
backoff; failures attempt AbortMultipartUpload. XML is parsed using Python's
standard library. Before uploading, an existence check reuses a verified identical
base; incremental conflicts retain the existing validated packing. Completion is
conditional (`If-None-Match: *`) to preserve immutable keys. A successful completion
must pass HEAD size validation and a full GET/SHA-256 comparison with the local
bundle before any manifest can reference it. Verification failure stops publication.
Small objects retain single PUT; `OMA_MIRROR_MULTIPART_MB` overrides the threshold
for offline tests. Base verification repositories and uploaded local bundles are
removed as soon as they are no longer needed.

Log `next base due` when the cumulative exceeds `OMA_MIRROR_MAX_MB` (512 MiB).
The cumulative is still published; the threshold never starts a full build on
hz1 or changes the existing failure counters/alerts. The old 48-link threshold
is unnecessary because each producer manifest has at most one link.

After a confirmed manifest publication, prune only unreferenced cumulative bundles
whose supersession is more than `OMA_MIRROR_KEEP_PREVIOUS_SECONDS` ago
(default **21600**, six hours).
The service environment or `/etc/oma-mirror/r2.env` can override this nonnegative
integer number of seconds. Durable `published-incrementals/*.record` files in
`OMA_MIRROR_STATE` mark observed and candidate links active before the manifest PUT.
Only a confirmed publication excluding a link stamps its `superseded_at`, once;
unchanged ticks never age a current link out or reset an already superseded link's
grace. Failed or uncertain publication leaves candidate links conservatively active.
Version 2 records distinguish active links from supersession timestamps; legacy
first-publication records receive a full new grace when confirmed unreferenced.
Keep this state across restarts. A cumulative current for days still gets the full
grace when replaced, including when `--base` replaces the old base plus cumulative.
When another host publishes a new base, the timer starts grace on its next
confirmed publication observing that replacement, conservatively extending retention.
Each successful tick revisits expired records, including when main is unchanged.

Never prune bases or objects in the current manifest. Existing ancestry guards
also retain links a concurrent base builder could reuse as a bridge. Failed or
ambiguous publication never prunes. Each deletion re-reads and validates the live
manifest; an unavailable or invalid manifest defers deletion. Failed deletions
retain their records for a later successful tick.

At 15-minute ticks, six hours retains about **25 cumulative bundles** (up to 26
at the exact expiry boundary, including the current one), plus retained bases.
At 512 MiB per cumulative this is about **12.5–13 GiB**; cumulatives are usually much
smaller. The 512 MiB threshold warns rather than caps size. Failed cleanup,
concurrent bridge protection, extra manual publications or a longer configured
grace period can temporarily increase retention. An old-manifest reader downloading
the ~4 GiB base can still fetch its cumulative during the grace period.

The consumer runs **before `actions/checkout`**:

1. Mirror: download/validate the manifest (both timestamps at most six hours old,
   at most five minutes in the future), sizes and checksums; clone the base and fetch
   each incremental locally when the chain has at most `OMA_MIRROR_MAX_LINKS`
   links (default 4). For a longer legacy chain, use only the base and the same
   single GitHub delta fetch; chain length alone does not reject the mirror.
   A chain-link HTTP 404 triggers exactly one manifest re-read and a retry using
   its new chain. Verified downloads (especially the base) are reused; the seed
   is rebuilt and size/SHA-256, chain continuity, freshness and immutable-key
   metadata checks apply again. A second 404 or any failed verification rejects
   the mirror and takes the existing cache/GitHub fallback, without another loop.
   All manifest entries are still validated, and downloaded bundles keep the
   bounded size/checksum checks. Verify the assembled repository and its main tip.
   Remove the bundle's own remote ref, fetch main from GitHub with protocol v2, no tags and
   `--negotiation-tip=<applied-tip>` (the base tip for a long chain), then require
   that fetch to have set main and main to descend from the applied bundle tip. A failed
   fetch is tried twice more, after 60 and 120 s plus jitter.
   **The GitHub tip/ancestry check is mandatory; there is no disable setting.**
2. On rejection or unavailability, restore `oma-ws-v1-*` with `actions/cache` and
   run the existing `ws_cache_fetch.sh` validation/backoff/stale-preservation policy.
3. If the cache is stale, retain it as WS (`ws_ok=1`, `stale=1`) but leave the
   executable workspace empty and run `actions/checkout` for fresh tools/data.
   If neither source works, use the existing GitHub checkout/clone retries.
   The manifest is tried three times with jitter, a bundle once (at most 900 s, given up
   under 5 MB/s for 30 s); cache/GitHub backoff stays intact.

The mirror's negotiated delta includes new blobs, so the initial sparse checkout
(`tools`, `data`, `.github`, plus cone-mode root files, depth 1) can be made from the
local seed. A second **local filtered clone** supplies WS: main only, non-shallow,
`blob:none`, no tags, index or worktree. It has the same shape as today's cached WS;
the temporary full seed is deleted. Subsequent application reads may hydrate blobs
from GitHub, just as before. A cache fallback likewise hydrates the bootstrap's
sparse files from GitHub; this is not a promise to remove all GitHub traffic. If
bootstrap hydration fails, the usable WS is retained for the later checks.
Consumer staging lives alongside WS under `/mnt/oma`, so installing its `.git`
uses a same-filesystem rename. Large local clones and full fsck have 15-minute
individual bounds within the mirror step's 25-minute overall limit; cache
fallback also has a 25-minute step limit. Retired lanes never save this cache.

Logs use `oma-source=mirror|cache|github-delta|github-clone|producer`, `bytes`,
`seconds` and a result where applicable. Mirror bytes count HTTP payloads including
failed attempts. Cache bytes are restored disk bytes; GitHub bytes are object disk
size/growth, **not exact wire bytes**. Cache timing covers validation/fetch/bootstrap;
Actions reports its own restore duration. Initial fallback `actions/checkout`
retains its own progress/timing logs. A mismatch or stale manifest never emits
`ok=1`; stale cache outputs still prevent saving today's cache.

The workflow embeds the trusted bootstrap scripts and manifest validator because they must run before
any checkout. After editing any of them, run `python3 tools/mirror_workflow.py`;
`--check` and the tests detect drift. Mirror-provided scripts are never executed
before GitHub tip verification. HTTPS and the controlled publishing account are
part of the trust boundary; the checksum alone is not an authenticity signature.

## One producer on hz1, every 15 minutes

Install `deploy/oma-mirror.service` and `deploy/oma-mirror.timer` in
`/etc/systemd/system/` on **hz1 only**, adjusting `ExecStart` if the checkout is not
at `/opt/open-math-agents`. Configure credentials below and publish a base first.
Then run these exact commands on hz1, in this order:

```sh
sudo systemctl daemon-reload
sudo systemd-run --wait --pipe --unit=oma-mirror-seed -p Nice=19 -p IOSchedulingClass=idle -p StateDirectory=oma-mirror /bin/bash /opt/open-math-agents/tools/mirror_snapshot.sh --seed
sudo systemctl enable --now oma-mirror.timer
```

Wait for seed to succeed before enabling the timer. The transient seed unit has
no `CPUQuota`, `MemoryMax`, or 880-second runtime limit. The script supplies its
separate long timeout. Units are shipped but not installed or
enabled by this change. Remove/disable any previous `mirror_snapshot.timer`
before enabling this one. The separate base workflow may publish concurrently;
conditional manifest updates reject stale publications for retry on the next run.

The service uses `Nice=19`, `IOSchedulingClass=idle`, `CPUQuota=50%`, and
`MemoryMax=2G` to give hz1's live checks priority. Its own persistent state is
`/var/lib/oma-mirror`; it does not reuse the live checking repos. It runs as root
to read the root-only config, with `ProtectSystem=strict`, `ProtectHome=true`,
`NoNewPrivileges=true`, and `StateDirectory=oma-mirror` as its writable directory.
The runtime limit is under 15 minutes; `flock` also prevents overlap with manual
invocations. A skipped overlapping invocation does not count as a failure.

Create `/etc/oma-mirror/` as root (mode 700) and `/etc/oma-mirror/r2.env` as root
(mode 600). The script itself reads this file; do not put secrets in ExecStart,
shell arguments, or the unit. Example **placeholders**, in shell assignment syntax:

```sh
OMA_MIRROR_R2_ACCOUNT_ID='<32-character-account-id>'
OMA_MIRROR_R2_BUCKET=oma-mirror
OMA_MIRROR_R2_ACCESS_KEY_ID='<bucket-scoped-write-key-id>'
OMA_MIRROR_R2_SECRET_ACCESS_KEY='<bucket-scoped-write-secret>'
# hz1's existing read-only Contents token file (the producer's default).
OMA_MIRROR_GITHUB_TOKEN_FILE=/etc/lts/github-read.token
# Alert after this many consecutive failed runs; default 3.
OMA_MIRROR_WARN_AFTER=3
# Retain superseded cumulatives for six hours (also set in the service environment).
OMA_MIRROR_KEEP_PREVIOUS_SECONDS=21600
```

Replace the placeholders before use. The script rejects a default config that
is not root-owned or has permissions other than 400/600. Uploads go through the
S3 API at `https://<account>.r2.cloudflarestorage.com/oma-mirror/...` using curl
[`--aws-sigv4 "aws:amz:auto:s3"`](https://curl.se/docs/manpage.html#--aws-sigv4); credentials
are in a mode-600 temporary curl config, removed on exit. No Node uploader, SDK, HF adapter, or dependency is added.
Producer prerequisites are Bash, Git, Python 3, curl with SigV4 support, GNU coreutils
(`timeout`, `sha256sum`, `stat`, `base64`), and `flock`. Consumers also use Python 3.

The producer fetches only `refs/heads/main` from
`https://github.com/lefttosolve2/open-math-agents`. It first reads the token from
`OMA_MIRROR_GITHUB_TOKEN_FILE` (default `/etc/lts/github-read.token`). If that file
is missing, unreadable or empty after trimming surrounding whitespace, it falls back to `OMA_MIRROR_GITHUB_TOKEN` from
the environment or `r2.env`. With neither source usable, it reports the file path
and exits; anonymous use requires the explicit `OMA_MIRROR_ANON=1` override.
CRLF file endings are accepted; embedded whitespace or control bytes reject the
token before any authenticated request.
The token must have read-only Contents access for this repository. It ignores
ambient Git credentials and tracing and writes
an `http.extraHeader` to a mode-600 temporary Git config selected through
`GIT_CONFIG_GLOBAL`, then removes that file on exit. Neither the raw token nor
its encoded authorization header appears in process arguments or logs.

Failed fetches, including HTTP 429s, use jittered exponential backoff starting at
30 seconds, doubling with up to 25% positive jitter and capped at 600 seconds.
Retries stop within a ten-minute fetch budget, reserving the remainder of the
15-minute slot for bundling and publication. A fetch gets only the remaining
fetch budget; the whole script has an 890-second timeout (plus at most 5 seconds to
stop), including manual incremental runs. Base and seed runs have a separate
three-hour bound. A retry that cannot fit is left to the next timer run. systemd supplies an additional runtime bound.

`last-tip` and `failures` in the state directory survive restarts. A candidate
must descend from or equal both the current published tip and the locally accepted
tip. The local watermark is written **before** uploading the manifest, so a lost
PUT response cannot cause rollback on retry. Every run reloads the store manifest
to adopt a newly published base. The counter is written ahead so interrupted runs
count too, and resets only after a successful fresh publication. Failures at or
above `OMA_MIRROR_WARN_AFTER` log `ALERT` to the systemd journal. A failed run does
not re-upload the multi-GB base. Keep the persistent state with the bucket.

`OMA_MIRROR_STORE` remains pluggable: `r2` (default) or `path`. For offline tests or
an existing HTTPS server, set `OMA_MIRROR_STORE=path`, `OMA_MIRROR_STATE` and
`OMA_MIRROR_PATH`. Path publication uses temporary files and atomic rename on the
same filesystem. The optional `OMA_MIRROR_ENV_FILE` override supports a different
owner-only config in development; the production path remains root-only. Upstream
is fixed; offline tests redirect transport with Git stubs rather than a production
upstream override.

## Consumer configuration

Public mode needs only repository variable
`OMA_MIRROR_URL=https://mirror.lefttosolve.com`, the custom domain for `oma-mirror`.
The manifest and all bundles are fetched with plain HTTPS GET, with no
write credentials in Actions. Configure `manifest.json` with
`Cache-Control: no-cache, max-age=0` and bundles with immutable caching; do not
install a custom-domain cache rule that overrides the manifest's freshness policy.

Optional private mode uses Actions secrets `OMA_MIRROR_R2_READ_KEY_ID` and
`OMA_MIRROR_R2_READ_SECRET`, scoped to read only this bucket. Set both or neither;
a half-configured pair rejects the mirror and uses the existing fallback. In
private mode, `OMA_MIRROR_URL` must be a base endpoint that accepts SigV4 GETs,
for example `https://<account>.r2.cloudflarestorage.com/oma-mirror`. A public R2
custom domain alone is not an S3 authentication endpoint. See Cloudflare
[S3 configuration](https://developers.cloudflare.com/r2/get-started/s3/) and
[custom-domain signing limitations](https://developers.cloudflare.com/r2/api/s3/presigned-urls/).
The URL is used as-is; there is no hostname rewriting or inferred account/bucket. All GETs use curl
SigV4 with `auto:s3` and credentials passed through environment variables into a
mode-600 temporary config, removed on exit. Neither public nor signed requests follow redirects.
GitHub tip verification and the six-hour age limit apply equally to both modes.

The workflow embeds trusted bootstrap scripts; after editing them, regenerate
with `python3 tools/mirror_workflow.py`. Offline checks (GNU tools on macOS):

```sh
PATH="/opt/homebrew/opt/coreutils/libexec/gnubin:/opt/homebrew/opt/util-linux/bin:$PATH" /opt/homebrew/bin/bash tests/test_mirror.sh
PATH="/opt/homebrew/opt/coreutils/libexec/gnubin:/opt/homebrew/opt/util-linux/bin:$PATH" /opt/homebrew/bin/bash tests/test_ws_cache_fetch.sh
PATH="/opt/homebrew/opt/coreutils/libexec/gnubin:/opt/homebrew/opt/util-linux/bin:$PATH" /opt/homebrew/bin/bash tests/test_batch_setup.sh
```

The mirror suite uses real local Git repositories and bundles, with offline Git
and curl transport stubs. It covers path publication through checkout, R2 endpoint
and upload ordering, public/custom-domain and signed GETs, credential-file modes
and cleanup, no secrets in Git/curl argv, jittered retries, lock contention,
the exact manifest schema, relative URL confinement, explicit seeding, 100 cumulative
updates with bounded grace-period retention, a paused old-manifest reader whose
cumulative was current for over six hours across incremental/base replacement
and lost publication replies, one-shot 404 manifest refresh and repeated-404 fallback, one-link and
60-link consumer paths, broken chains,
bad incremental checksums, prune-after-base ordering, 64 MiB multipart parts,
part retries/aborts, completion XML errors, HEAD/GET verification, 409 CAS retries,
no ambiguous manifest transport retries, partial creation/uploads, failure counters, rollback/divergence and lost PUT replies,
mandatory tip checks, stale manifests and workflow cache/GitHub fallbacks.

## proofs/ split — design note only

A future split could keep proof bodies in a separate versioned store while Git
retains the catalogue and immutable content references. It would need a migration
plan for historical references, availability/retention guarantees, and validation
that binds each retrieved body to its committed reference. Measure bundle size
and clone cost before deciding on that design. This amendment implements no split,
proof migration, new proof store, or change to `proofs/`; tier 1 still contains the
full main history and all its objects in the base plus its connected incremental chain.

## Tier 2 design note — not implemented

An hz1 bare mirror could serve Git smart HTTP over HTTPS to lanes and the merger,
with a bounded ref set for main and active PR heads. One updater would fetch those
refs; readers would negotiate incremental packs with hz1 and compare required tips
with GitHub. Authenticate readers, constrain/prune PR refs, retain objects needed
by active jobs, and measure bandwidth/availability before routing traffic. Landing
pushes would still target GitHub and refuse non-fast-forward updates. This change
does not build that server, change lane/merger routing, or mirror PR heads.
