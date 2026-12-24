#!/usr/bin/env bash
# Embedded before actions/checkout by mirror_workflow.py; no code is downloaded from the store.
# mirror: base + ordered incrementals -> verified seed -> sparse bootstrap + blobless, index-free WS.
# cache: existing ws_cache_fetch.sh policy, then a shallow sparse bootstrap from its local objects.
set +xv
set -euo pipefail
mode=${1:?mirror or cache}
: "${WS:?}" "${URL:?}" "${GITHUB_WORKSPACE:?}" "${RUNNER_TEMP:?}"
[[ $URL =~ ^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || exit 1
[[ $mode == mirror || $mode == cache ]] || exit 1
start=$SECONDS; bytes=0; result=failed
mkdir -p "$(dirname "$WS")"
scratch=$(mktemp -d "$(dirname "$WS")/oma-mirror.XXXXXX")
finish() {
  echo "oma-source=$mode result=$result bytes=$bytes seconds=$(( SECONDS - start ))"
  rm -rf "$scratch"
}
trap finish EXIT
trap 'exit 143' TERM HUP
trap 'exit 130' INT
# Never hydrate objects while inspecting data supplied by the mirror/cache.
g() { GIT_NO_LAZY_FETCH=1 timeout -k 10 180 git "$@"; }
# Multi-GB local operations share the workflow's overall 25-minute limit.
g_bulk() { GIT_NO_LAZY_FETCH=1 timeout -k 10 900 git "$@"; }
checkout_sparse() {
  local dir=$1
  # Artifact take needs actions/checkout first. Keep that trusted checkout when only WS needs a fallback.
  [[ ! -d $GITHUB_WORKSPACE/.git ]] || return 0
  git -C "$dir" sparse-checkout set tools data .github
  timeout -k 10 180 git -C "$dir" checkout -q main
  git -C "$dir" remote set-url origin "$URL"
  # A caller without an existing checkout must provide an empty workspace.
  [[ -z $(ls -A "$GITHUB_WORKSPACE") ]] || { echo 'bootstrap workspace is not empty'; return 1; }
  shopt -s dotglob
  mv "$dir"/* "$GITHUB_WORKSPACE/"
  shopt -u dotglob
}
if [[ $mode == cache ]]; then
  before=$(du -sk "$WS/.git" | awk '{print $1 * 1024}')
  bytes=$before  # restored disk size, including a cache later rejected as damaged
  GITHUB_OUTPUT="$scratch/cache.out" bash "$(dirname "$0")/ws_cache_fetch.sh"
  [[ -f $scratch/cache.out ]] && grep -qx ok=1 "$scratch/cache.out" || exit 1
  # A failure hydrating the sparse bootstrap must not discard a usable (possibly stale) WS.
  sed 's/^ok=1$/ws_ok=1/' "$scratch/cache.out" >> "$GITHUB_OUTPUT"
  # Keep stale WS for downstream refreshes, but obtain executable tools with actions/checkout.
  if grep -qx stale=1 "$scratch/cache.out"; then result=stale; exit 0; fi
  g clone -q --single-branch --branch main --no-tags --depth=1 --filter=blob:none --no-checkout \
    --upload-pack='git -c uploadpack.allowFilter=true upload-pack' "file://$WS" "$scratch/checkout"
  git -C "$scratch/checkout" remote set-url origin "$URL"
  # The cache has no blobs; only the bootstrap's sparse files are hydrated from GitHub.
  checkout_sparse "$scratch/checkout"
  echo ok=1 >> "$GITHUB_OUTPUT"
else
  [[ ${OMA_MIRROR_URL:-} == https://* ]] || { echo 'mirror requires HTTPS'; exit 1; }
  base=${OMA_MIRROR_URL%/}
  # A base URL can be any custom HTTPS domain/path; never derive an R2 hostname from it.
  python3 -I - "$base" <<'PY'
import sys, urllib.parse
u = urllib.parse.urlsplit(sys.argv[1])
assert u.scheme == 'https' and u.hostname and not (u.username or u.password or u.query or u.fragment), 'bad mirror base URL'
assert not any(c.isspace() or ord(c) < 32 for c in sys.argv[1]), 'bad mirror base URL'
PY
  # Never follow redirects: every mirror GET must stay on the configured endpoint.
  auth_args=()
  if [[ -n ${OMA_MIRROR_R2_READ_KEY_ID:-}${OMA_MIRROR_R2_READ_SECRET:-} ]]; then
    [[ -n ${OMA_MIRROR_R2_READ_KEY_ID:-} && -n ${OMA_MIRROR_R2_READ_SECRET:-} ]] || {
      echo 'both mirror read credentials are required' >&2; exit 1;
    }
    credentials="$OMA_MIRROR_R2_READ_KEY_ID:$OMA_MIRROR_R2_READ_SECRET"
    [[ $credentials != *$'\n'* && $credentials != *$'\r'* ]] || exit 1
    credentials=${credentials//\\/\\\\}; credentials=${credentials//\"/\\\"}
    (umask 077; printf 'user = "%s"\n' "$credentials" > "$scratch/curlconfig")
    chmod 600 "$scratch/curlconfig"
    unset credentials OMA_MIRROR_R2_READ_KEY_ID OMA_MIRROR_R2_READ_SECRET
    auth_args=(--config "$scratch/curlconfig" --aws-sigv4 'aws:amz:auto:s3')
  fi
  download() {
    local url=$1 dest=$2 limit=$3 tries=3 times=(--max-time 300) pause n status rc
    # A bundle can be several GB: one long try, given up when it is slow, never three from zero.
    if [[ $url == *.bundle ]]; then tries=1; times=(--max-time 900 --speed-limit 5242880 --speed-time 30); fi
    for (( n = 1; n <= tries; n++ )); do
      : > "$dest"
      rc=0
      status=$(curl -q "${auth_args[@]}" --fail --silent --show-error --proto '=https' \
          --connect-timeout 20 "${times[@]}" --max-filesize "$limit" \
          --output "$dest" --write-out '%{http_code}' "$url") || rc=$?
      [[ ! -f $dest ]] || bytes=$(( bytes + $(wc -c < "$dest") ))
      if (( rc == 0 )) && [[ $status == 200 ]]; then return 0; fi
      [[ $status != 404 ]] || return 44
      (( n < tries )) || return 1
      pause=$(( 5 * n + RANDOM % (5 * n + 1) )); sleep "$pause"
    done
  }
  for attempt in 0 1; do
    retry_chain=0
    download "$base/manifest.json" "$scratch/manifest.json" 16777216
    # Validate the entire chain before downloading objects or contacting GitHub.
    python3 -I "$(dirname "$0")/mirror_manifest.py" "$scratch/manifest.json" --fresh > "$scratch/fields"
    if (( attempt == 1 )); then
      # A refreshed manifest may change the chain/base, but cannot change bytes at a write-once key.
      python3 -I - "$scratch/previous.json" "$scratch/manifest.json" <<'PY'
import json, sys
def entries(path):
    m = json.load(open(path))
    return {b['url']: b for b in [m['base'], *m['chain']]}
old, new = map(entries, sys.argv[1:])
assert all(old[key] == new[key] for key in old.keys() & new.keys()), 'write-once bundle metadata changed'
PY
    fi
    : "${OMA_MIRROR_MAX_LINKS:=4}"
    [[ $OMA_MIRROR_MAX_LINKS =~ ^[0-9]{1,6}$ ]] || exit 1
    if (( $(wc -l < "$scratch/fields") - 1 > 10#$OMA_MIRROR_MAX_LINKS )); then
      echo 'oma-mirror: long chain; using base plus GitHub delta'
      head -1 "$scratch/fields" > "$scratch/base-fields"
      mv "$scratch/base-fields" "$scratch/fields"
    fi
    seed="$scratch/seed"
    while read -r from tip sha size path; do
      bundle="$scratch/$sha.bundle"
      if [[ ! -f $bundle ]]; then
        download_rc=0
        download "$base/$path" "$bundle" "$size" || download_rc=$?
        if (( download_rc != 0 )); then
          rm -f "$bundle"
          if (( download_rc == 44 && attempt == 0 )) && [[ $from != - ]]; then
            retry_chain=1; break
          fi
          exit 1
        fi
      fi
      [[ $(wc -c < "$bundle") -eq $size ]] || { echo 'bundle size mismatch'; exit 1; }
      [[ $(sha256sum "$bundle" | cut -d ' ' -f1) == "$sha" ]] || { echo 'bundle sha256 mismatch'; exit 1; }
      if [[ $from == - ]]; then
        g_bulk clone -q --single-branch --branch main --no-tags --no-checkout "$bundle" "$seed"
      else
        [[ $(g -C "$seed" rev-parse refs/heads/main) == "$from" ]] || { echo 'broken incremental chain'; exit 1; }
        g -C "$seed" bundle verify "$bundle"
        g -C "$seed" -c fetch.fsckObjects=true fetch -q --no-tags "$bundle" refs/heads/main:refs/remotes/bundle/main
        [[ $(g -C "$seed" rev-parse refs/remotes/bundle/main) == "$tip" ]] || { echo 'bundle tip mismatch'; exit 1; }
        g -C "$seed" update-ref refs/heads/main "$tip"
        g -C "$seed" merge-base --is-ancestor "$from" "$tip" || exit 1
      fi
      [[ $(g -C "$seed" rev-parse refs/heads/main) == "$tip" ]] || { echo 'bundle tip mismatch'; exit 1; }
    done < "$scratch/fields"
    (( retry_chain == 1 )) || break
    echo 'oma-mirror: chain link returned 404; re-reading manifest once'
    cp "$scratch/manifest.json" "$scratch/previous.json"
    rm -rf "$seed"
    # Keep verified bundles (especially the large base) for reuse by the new chain.
  done
  rm -f "$scratch"/*.bundle
  tip=$(tail -1 "$scratch/fields" | cut -d ' ' -f2)
  g_bulk -C "$seed" fsck --full --no-dangling
  git -C "$seed" remote set-url origin "$URL"
  # MANDATORY, with no bypass setting: main is what a negotiated delta fetch from GitHub brings. The bundle's own
  # remote ref goes first, so that only that fetch can set it. Two more tries after a refusal.
  g -C "$seed" update-ref -d refs/remotes/origin/main
  before=$(du -sk "$seed/.git/objects" | awk '{print $1 * 1024}')
  delta_start=$SECONDS; delta_rc=0
  for n in 1 2 3; do
    delta_rc=0
    timeout -k 10 180 git -C "$seed" -c protocol.version=2 -c gc.auto=0 -c maintenance.auto=false \
      fetch -q --no-tags --negotiation-tip="$tip" origin '+refs/heads/main:refs/remotes/origin/main' || delta_rc=$?
    (( delta_rc != 0 && n < 3 )) || break
    sleep "$(( 60 * n + RANDOM % (30 * n + 1) ))"
  done
  after=$(du -sk "$seed/.git/objects" | awk '{print $1 * 1024}')
  echo "oma-source=github-delta result=$delta_rc bytes=$(( after > before ? after - before : 0 )) seconds=$(( SECONDS - delta_start )) byte_kind=object-disk-growth"
  (( delta_rc == 0 )) || exit "$delta_rc"
  expected=$(g -C "$seed" rev-parse --verify -q refs/remotes/origin/main) && [[ $expected =~ ^[0-9a-f]{40}$ ]] || { echo 'GitHub main was not fetched'; exit 1; }
  g -C "$seed" merge-base --is-ancestor "$tip" "$expected" || { echo 'bundle tip is not on GitHub main'; exit 1; }
  g -C "$seed" update-ref refs/heads/main "$expected"
  # Keep the seed full so the initial sparse checkout needs no GitHub blob requests. Transfer only commits/trees
  # into WS via a local, filtered upload-pack: same no-index, no-tags, main-only partial clone as the old path.
  git -C "$seed" config uploadpack.allowFilter true
  g_bulk clone -q --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$seed" "$scratch/ws"
  git -C "$scratch/ws" remote set-url origin "$URL"
  g clone -q --single-branch --branch main --no-tags --depth=1 --filter=blob:none --no-checkout "file://$seed" "$scratch/checkout"
  checkout_sparse "$scratch/checkout"
  mkdir -p "$WS"
  [[ ! -e $WS/.git ]] || { echo 'WS already exists'; exit 1; }
  mv "$scratch/ws/.git" "$WS/.git"
  echo ok=1 >> "$GITHUB_OUTPUT"
fi
result=ok
