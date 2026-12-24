#!/usr/bin/env bash
# --base runs by hand/Actions with OMA_MIRROR_BASE_REPO (a job-local clone).
# Run --seed by hand before enabling hz1's --incremental timer.
set +xv
set -euo pipefail
umask 077
mode=${1:---incremental}
[[ $mode == --base || $mode == --seed || $mode == --incremental || $mode == --publish-dir ]] || { echo 'usage: mirror_snapshot.sh [--base|--seed|--incremental|--publish-dir DIR]' >&2; exit 2; }
args=("$mode"); marker=${2:-}; artifact_dir=
if [[ $mode == --publish-dir ]]; then
  artifact_dir=${2:?--publish-dir requires an artifact directory}
  args+=("$artifact_dir"); marker=${3:-}
fi
slot=10780; [[ $mode != --incremental ]] || slot=880
[[ $mode != --base ]] || slot=20400
if [[ $marker != --within-slot ]]; then
  exec timeout -k 5 "$(( slot + 10 ))" bash "$0" "${args[@]}" --within-slot
fi
start=$SECONDS
here=$(cd "$(dirname "$0")" && pwd)
config=${OMA_MIRROR_ENV_FILE:-/etc/oma-mirror/r2.env}
if [[ ${OMA_MIRROR_STORE:-r2} != dir && -e $config ]]; then
  owner=0
  [[ $config == /etc/oma-mirror/r2.env ]] || owner=$EUID
  [[ $(stat -c '%u:%a' "$config") == "$owner:600" || $(stat -c '%u:%a' "$config") == "$owner:400" ]] || {
    echo 'mirror env file must be owner-only (400/600), root-owned at /etc/oma-mirror/r2.env' >&2; exit 1;
  }
  source "$config"
fi
: "${OMA_MIRROR_STATE:=/var/lib/oma-mirror}" "${OMA_MIRROR_STORE:=r2}"
base_phase=${OMA_MIRROR_BASE_PHASE:-both}
[[ $base_phase == both || ( $mode == --base && $OMA_MIRROR_STORE == dir && ( $base_phase == build || $base_phase == check ) ) ]] || {
  echo 'OMA_MIRROR_BASE_PHASE must be build|check for a dir base (unset runs both)' >&2; exit 1;
}
: "${OMA_MIRROR_EPHEMERAL_BASE:=0}"
: "${OMA_MIRROR_SHORT_FETCH_RETRY:=1}"  # 1: at most 3 fetch tries (5 s, 15 s backoff); 0: the old long backoff
[[ $OMA_MIRROR_SHORT_FETCH_RETRY == 0 || $OMA_MIRROR_SHORT_FETCH_RETRY == 1 ]] || exit 1
[[ $OMA_MIRROR_EPHEMERAL_BASE == 0 || ( $OMA_MIRROR_EPHEMERAL_BASE == 1 && $mode == --base && $OMA_MIRROR_STORE == dir ) ]] || {
  echo 'ephemeral base requires the opt-in dir base build' >&2; exit 1;
}
: "${OMA_MIRROR_KEEP_PREVIOUS_SECONDS:=21600}"
[[ $OMA_MIRROR_KEEP_PREVIOUS_SECONDS =~ ^(0|[1-9][0-9]{0,8})$ ]] || exit 1
: "${OMA_MIRROR_WARN_AFTER:=3}" "${OMA_MIRROR_MAX_MB:=512}" "${OMA_MIRROR_MULTIPART_MB:=512}"
case "$OMA_MIRROR_STORE" in r2|path|dir) ;; *) exit 1;; esac
[[ $OMA_MIRROR_STORE != dir || $mode == --base ]] || { echo 'dir store requires --base' >&2; exit 1; }
[[ $mode != --publish-dir || $OMA_MIRROR_STORE == r2 ]] || { echo '--publish-dir requires the r2 store' >&2; exit 1; }
for n in "$OMA_MIRROR_WARN_AFTER" "$OMA_MIRROR_MAX_MB" "$OMA_MIRROR_MULTIPART_MB"; do
  [[ $n =~ ^[1-9][0-9]{0,5}$ ]] || exit 1
done
mkdir -p "$OMA_MIRROR_STATE"
exec 9> "$OMA_MIRROR_STATE/lock"
flock -n 9 || { echo 'mirror producer already running; skipped'; exit 0; }
# SIGKILL/OOM bypasses EXIT traps. The state lock proves these belong to dead runs.
rm -rf -- "$OMA_MIRROR_STATE"/publish.*
work=$(mktemp -d "$OMA_MIRROR_STATE/publish.XXXXXX")
path_tmp=
trap 'rm -rf "$work"; [[ -z $path_tmp ]] || rm -f "$path_tmp"' EXIT
trap 'exit 124' TERM INT HUP
remaining() { echo "$(( slot - (SECONDS - start) ))"; }
phase_log() {
  [[ $mode == --base ]] || return 0
  printf 'oma-mirror: phase=%s t=%s elapsed=%ss bytes=%s\n' \
    "$1" "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "$(( SECONDS - start ))" "$2" >&2
}
# Never inherit credentials or tracing; the read-only Contents token enters Git only through this 600 file.
for name in ${!GIT_TRACE@}; do unset "$name"; done
unset GIT_CURL_VERBOSE GIT_CONFIG_COUNT GIT_CONFIG_PARAMETERS GIT_ASKPASS SSH_ASKPASS
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL="$work/gitconfig" GIT_TERMINAL_PROMPT=0
printf '[credential]\n\thelper =\n[core]\n\taskPass =\n' > "$GIT_CONFIG_GLOBAL"
if [[ $mode == --incremental ]]; then
  printf '\tpackedGitLimit = 256m\n\tdeltaBaseCacheLimit = 64m\n[pack]\n\tthreads = 1\n\twindowMemory = 64m\n' >> "$GIT_CONFIG_GLOBAL"
fi
chmod 600 "$GIT_CONFIG_GLOBAL"
if [[ $mode != --seed && $mode != --publish-dir && $base_phase != check ]]; then
  token_file=${OMA_MIRROR_GITHUB_TOKEN_FILE:-/etc/lts/github-read.token}
  github_token=${OMA_MIRROR_GITHUB_TOKEN:-}
  unset OMA_MIRROR_GITHUB_TOKEN
  if [[ -f $token_file && -r $token_file ]]; then
    # Trim file line endings/padding, but reject embedded whitespace/control bytes (including NUL).
    file_token=$(python3 -I - "$token_file" <<'PY'
import pathlib, sys
token = pathlib.Path(sys.argv[1]).read_bytes().strip()
if any(c < 33 or c > 126 for c in token):
    sys.exit(1)
print(token.decode('ascii'), end='')
PY
    ) || { echo 'invalid GitHub token file; expected one token without embedded whitespace/control characters' >&2; exit 1; }
    [[ -z $file_token ]] || github_token=$file_token
    unset file_token
  fi
  if [[ -n $github_token ]]; then
    [[ ! $github_token =~ [[:space:][:cntrl:]] ]] || { echo 'invalid GitHub token: whitespace/control characters' >&2; exit 1; }
    auth=$(printf 'x-access-token:%s' "$github_token" | base64 | tr -d '\n')
    printf '[http "https://github.com/lefttosolve2/open-math-agents"]\n\textraHeader = Authorization: Basic %s\n' "$auth" >> "$GIT_CONFIG_GLOBAL"
    unset auth
  elif [[ ${OMA_MIRROR_ANON:-0} != 1 ]]; then
    printf 'GitHub token file is missing, unreadable or empty: %s (OMA_MIRROR_GITHUB_TOKEN_FILE); provide a read-only Contents token there or via OMA_MIRROR_GITHUB_TOKEN; anonymous requires OMA_MIRROR_ANON=1\n' "$token_file" >&2
    exit 1
  fi
  unset github_token token_file
fi
unset OMA_MIRROR_GITHUB_TOKEN
if [[ $OMA_MIRROR_STORE == r2 ]]; then
  : "${OMA_MIRROR_R2_ACCOUNT_ID:?}" "${OMA_MIRROR_R2_BUCKET:?}" \
    "${OMA_MIRROR_R2_ACCESS_KEY_ID:?}" "${OMA_MIRROR_R2_SECRET_ACCESS_KEY:?}"
  [[ $OMA_MIRROR_R2_ACCOUNT_ID =~ ^[a-fA-F0-9]{32}$ && $OMA_MIRROR_R2_BUCKET =~ ^[a-z0-9][a-z0-9-]{1,61}[a-z0-9]$ ]] || exit 1
  credentials="$OMA_MIRROR_R2_ACCESS_KEY_ID:$OMA_MIRROR_R2_SECRET_ACCESS_KEY"
  [[ $credentials != *$'\n'* && $credentials != *$'\r'* ]] || exit 1
  credentials=${credentials//\\/\\\\}; credentials=${credentials//\"/\\\"}
  printf 'user = "%s"\n' "$credentials" > "$work/curlconfig"
  chmod 600 "$work/curlconfig"
  unset credentials OMA_MIRROR_R2_ACCESS_KEY_ID OMA_MIRROR_R2_SECRET_ACCESS_KEY
  endpoint="https://$OMA_MIRROR_R2_ACCOUNT_ID.r2.cloudflarestorage.com/$OMA_MIRROR_R2_BUCKET"
elif [[ $OMA_MIRROR_STORE == path ]]; then
  : "${OMA_MIRROR_PATH:?directory served over HTTPS}"
  mkdir -p "$OMA_MIRROR_PATH"
else
  : "${OMA_MIRROR_OUT:?empty artifact output directory}"
  python3 -I "$here/mirror_artifact.py" directory "$OMA_MIRROR_OUT"
  if [[ $base_phase == build ]]; then
    python3 -I "$here/mirror_artifact.py" directory "$OMA_MIRROR_STATE/unchecked"
  fi
fi
validate_manifest() {
  if [[ $OMA_MIRROR_STORE == dir || $mode == --publish-dir ]]; then
    python3 -I "$here/mirror_artifact.py" manifest "$1"
  else
    python3 -I "$here/mirror_manifest.py" "$1"
  fi
}
# Authenticated GETs also supply the manifest ETag for a conditional, cross-host publication.
get() {
  local key=$1 dest=$2 limit=$3 status budget
  budget=$(remaining); (( budget > 5 )) || return 1
  if [[ $OMA_MIRROR_STORE == dir ]]; then
    # A fresh artifact has no remote state and never reads R2 credentials.
    return 44
  elif [[ $OMA_MIRROR_STORE == path ]]; then
    [[ -f $OMA_MIRROR_PATH/$key ]] || return 44
    cp "$OMA_MIRROR_PATH/$key" "$dest" || return 1
    [[ $(wc -c < "$dest") -le $limit ]] || return 1
  else
    status=$(curl -q --config "$work/curlconfig" --aws-sigv4 'aws:amz:auto:s3' \
      --silent --show-error --proto '=https' --connect-timeout 20 --max-time "$budget" \
      --retry 2 --retry-delay 5 --retry-max-time "$budget" \
      --max-filesize "$limit" --dump-header "$work/headers" --output "$dest" --write-out '%{http_code}' "$endpoint/$key") || return 1
    [[ $status != 404 ]] || return 44
    [[ $status == 200 ]] || return 1
  fi
}
# One signed request, without transport retries: callers decide which operations are safe to retry.
s3_request() {
  local method=$1 resource=$2 src=$3 dest=$4 headers=$5 budget digest
  shift 5
  local request=(--request "$method") payload=() limits=(--max-filesize 16777216)
  budget=$(remaining)
  if [[ $method == DELETE ]]; then
    # Abort gets a short best-effort attempt even when the operation exhausted its slot.
    (( budget > 5 && budget < 20 )) || budget=5
  else (( budget > 5 )) || return 1; fi
  if [[ $method == HEAD ]]; then request=(--head); limits=(); fi
  digest=$(printf '' | sha256sum | cut -d ' ' -f1)
  if [[ -n $src ]]; then
    digest=$(sha256sum "$src" | cut -d ' ' -f1)
    payload=(--upload-file "$src")
  elif [[ $method == POST ]]; then payload=(--header 'Content-Length: 0'); fi
  curl -q --config "$work/curlconfig" --aws-sigv4 'aws:amz:auto:s3' \
    --silent --show-error --proto '=https' --connect-timeout 20 --max-time "$budget" \
    "${request[@]}" "${payload[@]}" --header "x-amz-content-sha256: $digest" \
    "${limits[@]}" --output "$dest" --dump-header "$headers" --write-out '%{http_code}' \
    "$@" "$endpoint/$resource"
}
verify_uploaded() {
  local key=$1 digest=$2 size=$3 status budget
  status=$(s3_request HEAD "$key" '' /dev/null "$work/upload-headers") || return 1
  [[ $status == 200 ]] || return 1
  python3 -I - "$work/upload-headers" "$size" <<'PY' || return 1
import pathlib, sys
lengths = [line.split(':', 1)[1].strip() for line in pathlib.Path(sys.argv[1]).read_text().splitlines()
           if line.lower().startswith('content-length:')]
assert lengths and lengths[-1] == sys.argv[2], 'uploaded object size mismatch'
PY
  if [[ $mode == --publish-dir ]]; then
    # No multi-GB verification file. pipefail checks curl as well as the hash;
    # HTTP failure/redirects cannot pass on a matching body alone.
    budget=$(remaining); (( budget > 5 )) || return 1
    curl -q --config "$work/curlconfig" --aws-sigv4 'aws:amz:auto:s3' \
      --fail --silent --show-error --proto '=https' --connect-timeout 20 --max-time "$budget" \
      --max-filesize "$size" --dump-header "$work/stream-headers" \
      --output - "$endpoint/$key" | python3 -I "$here/mirror_artifact.py" hash-stream "$digest" "$size" || return 1
    python3 -I - "$work/stream-headers" <<'PY' || return 1
import pathlib, sys
statuses = [line.split()[1] for line in pathlib.Path(sys.argv[1]).read_text().splitlines()
            if line.startswith('HTTP/')]
assert statuses and statuses[-1] == '200', 'uploaded object GET failed'
PY
    return 0
  fi
  get "$key" "$work/upload-check.bundle" "$size" || return 1
  if [[ $(wc -c < "$work/upload-check.bundle") -ne $size || $(sha256sum "$work/upload-check.bundle" | cut -d ' ' -f1) != "$digest" ]]; then
    echo 'oma-mirror: uploaded object sha256/size mismatch' >&2
    return 1
  fi
  rm -f "$work/upload-check.bundle"
}
multipart_put() (
  # A subshell gives every error/exit/signal one best-effort abort, while preserving the producer's traps.
  src=$1; key=$2; digest=$3
  size=$(wc -c < "$src" | tr -d '[:space:]')
  upload_id=
  abort_upload() {
    rc=$?
    trap - EXIT
    if [[ -n $upload_id ]]; then
      s3_request DELETE "$key?uploadId=$upload_id" '' /dev/null "$work/abort-headers" >/dev/null || true
    fi
    exit "$rc"
  }
  trap abort_upload EXIT
  trap 'exit 124' TERM INT HUP
  status=$(s3_request HEAD "$key" '' /dev/null "$work/upload-headers") || exit 1
  if [[ $status == 200 ]]; then
    # Incremental conflicts need the existing pack's own metadata (packings can differ).
    [[ $key != inc/* ]] || exit 17
    verify_uploaded "$key" "$digest" "$size" || exit 1
    exit 0
  fi
  [[ $status == 404 ]] || exit 1
  init_rc=0
  status=$(s3_request POST "$key?uploads" '' "$work/multipart.xml" "$work/upload-headers" \
    --header 'Content-Type: application/octet-stream' --header 'Cache-Control: public, max-age=31536000, immutable') || init_rc=$?
  # If an unsuccessful request still delivered an upload ID, the exit trap can abort it.
  upload_id=$(python3 -I - "$work/multipart.xml" <<'PY'
import sys, urllib.parse, xml.etree.ElementTree as ET
root = ET.parse(sys.argv[1]).getroot()
assert root.tag.rsplit('}', 1)[-1] == 'InitiateMultipartUploadResult'
ids = [e.text for e in root if e.tag.rsplit('}', 1)[-1] == 'UploadId']
assert len(ids) == 1 and ids[0] and len(ids[0]) <= 4096
print(urllib.parse.quote(ids[0], safe=''))
PY
  ) || exit 1
  (( init_rc == 0 )) && [[ $status == 200 ]] || exit 1
  : > "$work/part-etags" || exit 1
  part=1; offset=0
  while (( offset < size )); do
    python3 -I - "$src" "$work/upload.part" "$offset" <<'PY' || exit 1
import sys
with open(sys.argv[1], 'rb') as src, open(sys.argv[2], 'wb') as dest:
    src.seek(int(sys.argv[3]))
    dest.write(src.read(64 * 1024**2))
PY
    ok=0
    for attempt in 1 2 3; do
      if status=$(s3_request PUT "$key?partNumber=$part&uploadId=$upload_id" "$work/upload.part" /dev/null "$work/part-headers") && [[ $status == 200 ]]; then
        ok=1; break
      fi
      (( attempt < 3 )) || break
      pause=$(( 5 * 2 ** (attempt - 1) ))
      (( $(remaining) > pause + 5 )) || break
      sleep "$pause"
    done
    (( ok )) || exit 1
    python3 -I - "$work/part-headers" "$part" >> "$work/part-etags" <<'PY' || exit 1
import json, pathlib, re, sys
etags = [line.split(':', 1)[1].strip() for line in pathlib.Path(sys.argv[1]).read_text().splitlines()
         if line.lower().startswith('etag:')]
assert etags and re.fullmatch(r'"[a-zA-Z0-9-]+"', etags[-1]), 'missing/invalid part ETag'
print(json.dumps([int(sys.argv[2]), etags[-1]]))
PY
    offset=$(( offset + $(wc -c < "$work/upload.part") )); part=$(( part + 1 ))
  done
  rm -f "$work/upload.part"
  python3 -I - "$work/part-etags" "$work/complete.xml" <<'PY' || exit 1
import json, sys, xml.etree.ElementTree as ET
root = ET.Element('CompleteMultipartUpload')
for line in open(sys.argv[1]):
    number, etag = json.loads(line)
    part = ET.SubElement(root, 'Part')
    ET.SubElement(part, 'PartNumber').text = str(number)
    ET.SubElement(part, 'ETag').text = etag
ET.ElementTree(root).write(sys.argv[2], encoding='utf-8', xml_declaration=True)
PY
  status=$(s3_request POST "$key?uploadId=$upload_id" "$work/complete.xml" "$work/multipart.xml" "$work/upload-headers" \
    --header 'Content-Type: application/xml' --header 'If-None-Match: *') || exit 1
  if [[ $status == 409 || $status == 412 ]]; then
    [[ $key != inc/* ]] || exit 17
    verify_uploaded "$key" "$digest" "$size" || exit 1
    exit 0
  fi
  [[ $status == 200 ]] || exit 1
  # S3 can send an Error XML body after starting a 200 response.
  python3 -I - "$work/multipart.xml" <<'PY' || exit 1
import sys, xml.etree.ElementTree as ET
root = ET.parse(sys.argv[1]).getroot()
assert root.tag.rsplit('}', 1)[-1] == 'CompleteMultipartUploadResult', 'multipart completion failed'
assert not any(e.tag.rsplit('}', 1)[-1] == 'Error' for e in root.iter())
PY
  verify_uploaded "$key" "$digest" "$size" || exit 1
  upload_id=
)
put() {
  local src=$1 key=$2 digest=$3 budget cache content status current rc=0
  local conditional=() retries=()
  budget=$(remaining); (( budget > 5 )) || return 1
  if [[ $OMA_MIRROR_STORE == dir ]]; then
    if [[ $key == manifest.json ]]; then
      python3 -I "$here/mirror_artifact.py" space "$OMA_MIRROR_OUT/manifest.json" manifest || return 1
      if ! cp "$src" "$OMA_MIRROR_OUT/manifest.json" ||
          ! python3 -I "$here/mirror_artifact.py" hash-stream "$digest" "$(wc -c < "$src")" < "$OMA_MIRROR_OUT/manifest.json"; then
        rm -f "$OMA_MIRROR_OUT/manifest.json"
        return 1
      fi
    else
      python3 -I "$here/mirror_artifact.py" stage "$src" "$OMA_MIRROR_OUT/$key" "$digest" "$(wc -c < "$src")" || return 1
    fi
  elif [[ $OMA_MIRROR_STORE == path ]]; then
    # Shared store lock + compare-and-swap for independent local producers.
    exec 8> "$OMA_MIRROR_PATH/.manifest.lock"
    flock 8 || return 1
    if [[ $key == manifest.json ]]; then
      current=missing
      [[ ! -f $OMA_MIRROR_PATH/$key ]] || current=$(sha256sum "$OMA_MIRROR_PATH/$key" | cut -d ' ' -f1)
      if [[ $current != "$expected" ]]; then flock -u 8; echo 'mirror manifest changed' >&2; return 18; fi
    fi
    mkdir -p -m 755 "$OMA_MIRROR_PATH/$(dirname "$key")" || { flock -u 8; return 1; }
    path_tmp=$(mktemp "$OMA_MIRROR_PATH/.upload.XXXXXX") || return 1
    if ! cp "$src" "$path_tmp" || ! chmod 644 "$path_tmp"; then
      rm -f "$path_tmp"; path_tmp=; flock -u 8; return 1
    fi
    if [[ $key == inc/* ]]; then
      # Atomic no-clobber publication, even if a writer does not take our lock.
      ln -T "$path_tmp" "$OMA_MIRROR_PATH/$key" 2>/dev/null || rc=$?
      if (( rc != 0 )) && [[ -f $OMA_MIRROR_PATH/$key ]]; then rc=17; fi
      rm -f "$path_tmp"
    else
      mv -f "$path_tmp" "$OMA_MIRROR_PATH/$key" || rc=$?
      (( rc == 0 )) || rm -f "$path_tmp"
    fi
    path_tmp=; flock -u 8
    return "$rc"
  else
    cache='public, max-age=31536000, immutable'; content=application/octet-stream
    if [[ $key == manifest.json ]]; then
      cache='no-cache, max-age=0'; content=application/json
      if [[ $expected == missing ]]; then conditional=(--header 'If-None-Match: *')
      else conditional=(--header "If-Match: $expected"); fi
    elif [[ $key == inc/* ]]; then
      conditional=(--header 'If-None-Match: *')
    fi
    if [[ $key != manifest.json ]]; then
      if (( $(wc -c < "$src") > OMA_MIRROR_MULTIPART_MB * 1024 * 1024 )); then
        multipart_put "$src" "$key" "$digest"
        return $?
      fi
      retries=(--retry 2 --retry-delay 5 --retry-max-time "$budget")
    fi
    status=$(curl -q --config "$work/curlconfig" --aws-sigv4 'aws:amz:auto:s3' \
      --fail --silent --show-error --proto '=https' --connect-timeout 20 --max-time "$budget" \
      "${retries[@]}" --output /dev/null --write-out '%{http_code}' \
      --header "x-amz-content-sha256: $digest" --header "Content-Type: $content" \
      --header "Cache-Control: $cache" "${conditional[@]}" --upload-file "$src" "$endpoint/$key") || rc=$?
    if [[ $key == inc/* && ( $status == 412 || $status == 409 ) ]]; then return 17; fi
    if [[ $key == manifest.json && ( $status == 412 || $status == 409 ) ]]; then return 18; fi
    (( rc == 0 )) || return 1
    [[ $status =~ ^2[0-9][0-9]$ ]] || return 1
  fi
}
# Observed or possibly published links are active until a confirmed publication
# excludes them. Version old records conservatively: publication time is not expiry.
record_incrementals() {
  python3 -I - "$1" "$OMA_MIRROR_STATE/published-incrementals" "${2:-referenced}" <<'PYRECORD'
import pathlib, sys, time
fields, directory = map(pathlib.Path, sys.argv[1:3])
directory.mkdir(exist_ok=True)
now = int(time.time())
def write(record, state, line):
    temporary = record.with_suffix('.tmp')
    temporary.write_text(f'v2 {state} {line}\n')
    temporary.replace(record)
referenced = set()
for line in fields.read_text().splitlines():
    start, tip, sha, size, key = line.split()
    if start == '-':
        continue
    record = directory / (key.removeprefix('inc/') + '.record')
    referenced.add(record)
    write(record, 'active', line)
if sys.argv[3] == 'confirmed':
    for record in directory.glob('*.record'):
        if record in referenced:
            continue
        fields = record.read_text().split()
        if len(fields) == 6:  # Legacy first-publication timestamp: start a full grace.
            line = ' '.join(fields[1:])
        elif len(fields) == 7 and fields[:2] == ['v2', 'active']:
            line = ' '.join(fields[2:])
        else:
            continue  # Already superseded (or unknown format); never advance expiry.
        write(record, now, line)
PYRECORD
}
remove_incremental() (
  local key=$1 budget status
  [[ $key =~ ^inc/[0-9a-f]{12}-[0-9a-f]{12}\.bundle$ ]] || return 1
  # Keep the live read and deletion under the shared lock for path publishers.
  # R2 publishers cannot reintroduce an older link once base tips only advance.
  if [[ $OMA_MIRROR_STORE == path ]]; then
    exec 8> "$OMA_MIRROR_PATH/.manifest.lock"
    flock 8 || return 1
  fi
  get manifest.json "$work/live.json" 16777216 || return 1
  validate_manifest "$work/live.json" > "$work/live-chain" || return 1
  record_incrementals "$work/live-chain" || return 1
  if grep -Fq " $key" "$work/live-chain"; then return 2; fi
  if [[ $OMA_MIRROR_STORE == path ]]; then rm -f "$OMA_MIRROR_PATH/$key"
  else
    budget=$(remaining); (( budget > 5 )) || return 1
    status=$(curl -q --config "$work/curlconfig" --aws-sigv4 'aws:amz:auto:s3' \
      --fail --silent --show-error --proto '=https' --connect-timeout 20 --max-time "$budget" \
      --request DELETE --output /dev/null --write-out '%{http_code}' "$endpoint/$key") || return 1
    [[ $status =~ ^2[0-9][0-9]$ ]] || return 1
  fi
)
failures=0
[[ ! -f $OMA_MIRROR_STATE/failures ]] || read -r failures < "$OMA_MIRROR_STATE/failures"
[[ $failures =~ ^[0-9]{1,9}$ ]] || exit 1
if [[ $mode != --seed ]]; then
  failures=$(( 10#$failures + 1 ))
  printf '%s\n' "$failures" > "$work/failures"; mv -f "$work/failures" "$OMA_MIRROR_STATE/failures"
fi
loaded=0; publishing=0
finish() {
  local rc=$?
  trap - EXIT
  set +e
  if (( rc != 0 )); then
    echo "oma-source=producer result=failed failures=$failures; retaining last good snapshot" >&2
    if (( failures >= OMA_MIRROR_WARN_AFTER )); then echo "ALERT: oma-mirror has failed $failures consecutive runs" >&2; fi
    # Never roll back an ambiguous PUT or a competing publisher. Failure-only updates preserve timestamps.
    if [[ $mode == --incremental ]] && (( loaded && ! publishing )); then
      python3 -I - "$work/old.json" "$failures" > "$work/failed.json" <<'PY'
import json, sys
m = json.load(open(sys.argv[1])); m['failures'] = int(sys.argv[2]); print(json.dumps(m))
PY
      put "$work/failed.json" manifest.json "$(sha256sum "$work/failed.json" | cut -d ' ' -f1)" || true
    fi
  fi
  rm -rf "$work"; [[ -z $path_tmp ]] || rm -f "$path_tmp"
  exit "$rc"
}
trap finish EXIT
load_manifest() {
  loaded=0; expected=missing; local rc=0
  get manifest.json "$work/old.json" 16777216 || rc=$?
  if (( rc == 0 )); then
    if [[ $OMA_MIRROR_STORE == path ]]; then expected=$(sha256sum "$work/old.json" | cut -d ' ' -f1)
    else
      expected=$(awk 'tolower($1)=="etag:" {gsub("\r", "", $2); print $2}' "$work/headers" | tail -1)
      [[ $expected =~ ^\"[a-zA-Z0-9-]+\"$ ]] || { echo 'missing/invalid manifest ETag' >&2; exit 1; }
    fi
    validate_manifest "$work/old.json" > "$work/chain"
    record_incrementals "$work/chain"
    loaded=1
  elif (( rc != 44 )); then exit 1
  elif [[ $mode != --base && $mode != --publish-dir ]]; then echo 'publish a base with --base before starting the incremental timer' >&2; exit 1
  fi
}
if [[ $mode == --publish-dir ]]; then
  # Verify the entire closed set before any remote request or upload. Never execute artifact code.
  python3 -I "$here/mirror_artifact.py" verify "$artifact_dir" > "$work/new-chain"
  artifact_dir=$(cd "$artifact_dir" && pwd)
  python3 -I "$here/mirror_artifact.py" space "$work/manifest.json" manifest
  cp "$artifact_dir/manifest.json" "$work/manifest.json"
  repo="$work/artifact.git"
  git init -q --bare "$repo"
  while read -r from to sha size key; do
    GIT_NO_LAZY_FETCH=1 git -C "$repo" bundle verify "$artifact_dir/$key"
    python3 -I "$here/mirror_artifact.py" space "$repo" "$(( size + 16777216 ))"
    GIT_NO_LAZY_FETCH=1 git -C "$repo" -c gc.auto=0 -c maintenance.auto=false \
      fetch -q --no-tags "$artifact_dir/$key" refs/heads/main:refs/heads/main
    [[ $(git -C "$repo" rev-parse main) == "$to" ]]
  done < "$work/new-chain"
  base_tip=$(head -1 "$work/new-chain" | cut -d ' ' -f2)
  new_tip=$(tail -1 "$work/new-chain" | cut -d ' ' -f2)
  guard_artifact() {
    # Same ancestry/watermark guards as --base, with no fetch, bridge, or rewrite.
    if (( loaded )); then
      for pair in "$(head -1 "$work/chain" | cut -d ' ' -f2) $base_tip" "$(tail -1 "$work/chain" | cut -d ' ' -f2) $new_tip"; do
        read -r accepted candidate <<< "$pair"
        GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$accepted" "$candidate" 2>/dev/null || {
          echo 'oma-mirror: refusing an older or divergent artifact tip' >&2; return 1;
        }
      done
      python3 -I "$here/mirror_artifact.py" advance "$work/manifest.json" "$work/old.json" || return 1
    fi
    if [[ -f $OMA_MIRROR_STATE/last-tip ]]; then
      read -r accepted < "$OMA_MIRROR_STATE/last-tip"
      [[ $accepted =~ ^[0-9a-f]{40}$ ]] || return 1
      GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$accepted" "$new_tip" 2>/dev/null || {
        echo 'oma-mirror: refusing artifact behind local watermark' >&2; return 1;
      }
    fi
  }
  load_manifest
  guard_artifact
  while read -r from to sha size key; do
    publish_rc=0
    put "$artifact_dir/$key" "$key" "$sha" || publish_rc=$?
    if (( publish_rc == 17 )); then
      # An existing incremental must match exactly; rewriting the manifest is forbidden.
      verify_uploaded "$key" "$sha" "$size"
    else (( publish_rc == 0 )) || exit "$publish_rc"; fi
  done < "$work/new-chain"
  for publish_attempt in 1 2 3; do
    load_manifest
    guard_artifact
    printf '%s\n' "$new_tip" > "$work/last-tip"; mv -f "$work/last-tip" "$OMA_MIRROR_STATE/last-tip"
    record_incrementals "$work/new-chain"
    publishing=1; publish_rc=0
    put "$work/manifest.json" manifest.json "$(sha256sum "$work/manifest.json" | cut -d ' ' -f1)" || publish_rc=$?
    (( publish_rc != 0 )) || break
    [[ $publish_rc == 18 && $publish_attempt -lt 3 ]] || exit "$publish_rc"
  done
  record_incrementals "$work/new-chain" confirmed
  printf '0\n' > "$work/failures"; mv -f "$work/failures" "$OMA_MIRROR_STATE/failures"
  echo "oma-source=producer result=ok mode=$mode store=$OMA_MIRROR_STORE tip=$new_tip"
  exit 0
fi
load_manifest
url=https://github.com/lefttosolve2/open-math-agents
if [[ $base_phase == check ]]; then
  python3 -I "$here/mirror_artifact.py" resume "$OMA_MIRROR_STATE/unchecked" > "$work/checkpoint"
  read -r new_tip sha size fetched_now < "$work/checkpoint"
  repo="$work/verify.git"; old_tip=
else
if [[ $mode == --base ]]; then
  if [[ $OMA_MIRROR_EPHEMERAL_BASE == 1 ]]; then
    # Only this private, script-created repo may be released before verification.
    repo="$work/build.git"
    git init -q --bare --initial-branch=main "$repo"
  else
    : "${OMA_MIRROR_BASE_REPO:?--base requires a job-local clone, never hz1 oma.git}"
    repo=$OMA_MIRROR_BASE_REPO
  fi
  [[ $(git -C "$repo" rev-parse --is-shallow-repository) == false ]]
else
  repo="$OMA_MIRROR_STATE/incremental.git"
  if [[ ! -d $repo ]]; then
    [[ $mode == --seed ]] || { echo 'oma-mirror: incremental.git is missing; run --seed first' >&2; exit 1; }
    git init -q --bare --initial-branch=main "$work/seed.git"
    while read -r from to sha size path; do
      get "$path" "$work/seed.bundle" "$size"
      [[ $(wc -c < "$work/seed.bundle") -eq $size && $(sha256sum "$work/seed.bundle" | cut -d ' ' -f1) == "$sha" ]]
      # The base was fully checked by its producer and its bytes were just verified.
      # Avoid repeating the base producer's full object fsck.
      seed_fsck=true; [[ $from != - ]] || seed_fsck=false
      GIT_NO_LAZY_FETCH=1 git -C "$work/seed.git" -c gc.auto=0 -c maintenance.auto=false \
        -c fetch.fsckObjects="$seed_fsck" fetch -q --no-tags "$work/seed.bundle" refs/heads/main:refs/heads/main
      [[ $(git -C "$work/seed.git" rev-parse main) == "$to" ]]
      rm -f "$work/seed.bundle"
    done < "$work/chain"
    mv "$work/seed.git" "$repo"
  fi
  [[ $(git -C "$repo" rev-parse --is-bare-repository) == true && ! -f $repo/shallow ]]
  [[ ! -f $repo/objects/info/alternates && -z $(git -C "$repo" config --get-regexp 'remote\..*\.(promisor|partialclonefilter)' || true) ]]
fi
if [[ $mode == --seed ]]; then
  echo "oma-source=producer result=ok mode=--seed seconds=$(( SECONDS - start )); incremental.git ready"
  exit 0
fi
if git -C "$repo" remote get-url origin >/dev/null 2>&1; then git -C "$repo" remote set-url origin "$url"
else git -C "$repo" remote add origin "$url"; fi
# A cached WS is blobless. Only the base job may hydrate it, in one unfiltered refetch (no per-blob requests).
git -C "$repo" config remote.origin.tagOpt --no-tags
if [[ $mode == --incremental ]]; then git -C "$repo" config remote.origin.fetch '+refs/heads/main:refs/heads/main'; fi
fetch_flags=(); ref=refs/heads/main
if [[ $mode == --base ]]; then
  ref=refs/remotes/origin/main
  if [[ $(git -C "$repo" config --get remote.origin.promisor || true) == true ]]; then fetch_flags=(--refetch --no-filter); fi
fi
fetch_cap=600; [[ $mode != --base ]] || fetch_cap=3600
fetch_main() {
  fetch_start=$SECONDS; waited=0; delay=30; ok=0; attempt=0
  [[ $OMA_MIRROR_SHORT_FETCH_RETRY != 1 ]] || delay=5
  while :; do
    elapsed=$(( SECONDS - fetch_start )); (( elapsed >= waited )) || elapsed=$waited
    budget=$(( fetch_cap - elapsed )); (( budget > 5 )) || break
    attempt=$(( attempt + 1 ))
    if [[ $OMA_MIRROR_STORE == dir ]]; then
      python3 -I "$here/mirror_artifact.py" space "$repo" bundle
    fi
    if timeout -k 2 "$budget" git -C "$repo" -c protocol.version=2 -c gc.auto=0 -c maintenance.auto=false \
        fetch -q --no-tags "${fetch_flags[@]}" origin "+refs/heads/main:$ref"; then ok=1; break; fi
    [[ $OMA_MIRROR_SHORT_FETCH_RETRY != 1 || $attempt -lt 3 ]] || break
    pause=$(( delay + RANDOM % (delay / 4 + 1) )); (( pause <= 600 )) || pause=600
    elapsed=$(( SECONDS - fetch_start )); (( elapsed >= waited )) || elapsed=$waited
    (( elapsed + pause + 5 < fetch_cap )) || break
    echo "oma-mirror: GitHub fetch attempt=$attempt failed; retry in ${pause}s" >&2
    sleep "$pause"; waited=$(( elapsed + pause ))
    if [[ $OMA_MIRROR_SHORT_FETCH_RETRY == 1 ]]; then delay=15
    else delay=$(( delay * 2 )); (( delay <= 600 )) || delay=600; fi
  done
  (( ok )) || { echo "oma-mirror: GitHub fetch failed after $attempt attempts (budget ${fetch_cap}s); stopping" >&2; exit 1; }
  new_tip=$(git -C "$repo" rev-parse "$ref")
  fetched_now=$(date -u +%Y-%m-%dT%H:%M:%SZ)
}
fetch_main
if [[ $mode == --base ]]; then
  objects=$(git -C "$repo" rev-parse --path-format=absolute --git-path objects)
  phase_log fetch "$(( $(du -sk "$objects" | cut -f1) * 1024 ))"
fi
old_tip=
if (( loaded )); then
  old_tip=$(tail -1 "$work/chain" | cut -d ' ' -f2)
  GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$old_tip" "$new_tip" || { echo 'oma-mirror: refusing an older or divergent GitHub tip' >&2; exit 1; }
fi
# Persist a watermark before a possibly ambiguous manifest PUT; never accept GitHub rollback on retry.
if [[ -f $OMA_MIRROR_STATE/last-tip ]]; then
  read -r accepted < "$OMA_MIRROR_STATE/last-tip"
  [[ $accepted =~ ^[0-9a-f]{40}$ ]]
  GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$accepted" "$new_tip" || { echo 'oma-mirror: refusing an older or divergent GitHub tip' >&2; exit 1; }
fi
git -C "$repo" update-ref refs/heads/main "$new_tip"
fetched_now=$(date -u +%Y-%m-%dT%H:%M:%SZ)
fi
verify_bundle() {
  local bundle=$1 bundle_bytes
  bundle_bytes=$(wc -c < "$bundle" | tr -d '[:space:]')
  rm -rf "$work/verify.git"
  git init -q --bare "$work/verify.git"
  if [[ $bundle_kind == incremental ]]; then
    # Reuse the private repo's objects only for local verification, avoiding another full copy/fsck every 15 min.
    git -C "$repo" rev-parse --path-format=absolute --git-path objects > "$work/verify.git/objects/info/alternates"
    git -C "$work/verify.git" update-ref refs/heads/main "$bundle_from"
  fi
  if [[ $base_phase != check ]]; then
    GIT_NO_LAZY_FETCH=1 git -C "$work/verify.git" bundle verify "$bundle"
    [[ $bundle_kind != base ]] || phase_log bundle-verify "$bundle_bytes"
  fi
  if [[ $base_phase == build ]]; then
    python3 -I "$here/mirror_artifact.py" checkpoint "$OMA_MIRROR_STATE/unchecked" "$bundle" "$new_tip" "$fetched_now"
    echo 'oma-mirror: saved unchecked base; object and connectivity checks are still required' >&2
    exit 0
  fi
  # Always unpack: fetch can skip reading the pack when alternates already contain its tip.
  # Bases use explicit strict index-pack; unbundle ignores transfer.fsckObjects.
  if [[ $OMA_MIRROR_STORE == dir ]]; then
    python3 -I "$here/mirror_artifact.py" space "$work/verify.git" "$(( $(wc -c < "$bundle") + 16777216 ))"
  fi
  if [[ $bundle_kind == base ]]; then
    GIT_NO_LAZY_FETCH=1 python3 -I "$here/mirror_artifact.py" index-base "$bundle" "$work/verify.git" "$new_tip" > /dev/null
    # Strict indexing fuses import and object validation into one pass.
    phase_log unbundle "$bundle_bytes"
    phase_log object-check "$bundle_bytes"
  else
    GIT_NO_LAZY_FETCH=1 git -C "$work/verify.git" -c pack.threads=1 bundle unbundle "$bundle" > "$work/heads"
    [[ $(cat "$work/heads") == "$new_tip refs/heads/main" ]]
  fi
  git -C "$work/verify.git" update-ref refs/heads/main "$new_tip"
  if [[ $bundle_kind == base ]]; then
    GIT_NO_LAZY_FETCH=1 git -C "$work/verify.git" fsck --connectivity-only --no-dangling
    phase_log connectivity "$bundle_bytes"
    if [[ $base_phase == check && -f $OMA_MIRROR_STATE/last-tip ]]; then
      read -r accepted < "$OMA_MIRROR_STATE/last-tip"
      [[ $accepted =~ ^[0-9a-f]{40}$ ]]
      GIT_NO_LAZY_FETCH=1 git -C "$work/verify.git" merge-base --is-ancestor "$accepted" "$new_tip"
    fi
    if [[ $OMA_MIRROR_EPHEMERAL_BASE == 1 || $base_phase == check ]]; then repo="$work/verify.git"
    else rm -rf "$work/verify.git"; fi
  fi
  if [[ $base_phase != check ]]; then
    sha=$(sha256sum "$bundle" | cut -d ' ' -f1); size=$bundle_bytes
  fi
}
make_bundle() {
  local rc=0 existing_from existing_to existing_sha existing_size existing_url
  local bundle="$work/new.bundle" pack_config=(-c pack.threads=1 -c pack.windowMemory=64m)
  if [[ $base_phase == check ]]; then
    bundle="$OMA_MIRROR_STATE/unchecked/base.bundle"
  else
    if [[ $OMA_MIRROR_STORE == dir ]]; then
      python3 -I "$here/mirror_artifact.py" space "$work/new.bundle" bundle
    fi
    [[ $bundle_kind != base ]] || pack_config=(-c pack.threads=0 -c pack.windowMemory=256m)
    GIT_NO_LAZY_FETCH=1 git -C "$repo" "${pack_config[@]}" bundle create "$bundle" "${revisions[@]}"
    [[ $bundle_kind != base ]] || phase_log bundle-create "$(wc -c < "$bundle" | tr -d '[:space:]')"
    if [[ $OMA_MIRROR_EPHEMERAL_BASE == 1 ]]; then
      [[ $repo == "$work/build.git" && $bundle_kind == base ]]
      rm -rf -- "$work/build.git"
    fi
  fi
  verify_bundle "$bundle"
  if [[ $bundle_kind == base ]]; then bundle_url="base/$sha.bundle"
  else bundle_url="inc/${bundle_from:0:12}-${new_tip:0:12}.bundle"; fi
  put "$bundle" "$bundle_url" "$sha" || rc=$?
  if (( rc == 17 )); then
    # Another producer/retry owns this key. Validate its bytes and retain its checksum,
    # never replace it with a different packing of the same commit range.
    existing_sha=; existing_size=107374182400
    if (( loaded )) && read -r existing_from existing_to existing_sha existing_size existing_url < <(awk -v url="$bundle_url" '$5 == url' "$work/chain"); then
      [[ $existing_from == "$bundle_from" && $existing_to == "$new_tip" ]] || return 1
    else existing_sha=; existing_size=107374182400; fi
    get "$bundle_url" "$work/existing.bundle" "$existing_size"
    if [[ -n $existing_sha ]]; then
      [[ $(sha256sum "$work/existing.bundle" | cut -d ' ' -f1) == "$existing_sha" && $(wc -c < "$work/existing.bundle") -eq $existing_size ]] || {
        echo 'existing incremental checksum/size mismatch' >&2; return 1;
      }
    fi
    verify_bundle "$work/existing.bundle"
    # Alternates let Git see newer objects too. Check that a consumer at bundle_from
    # can satisfy every prerequisite, and that the downloaded pack itself supplies
    # every object needed beyond that history.
    python3 -I - "$work/existing.bundle" > "$work/prerequisites" <<'PY'
import re, sys
with open(sys.argv[1], 'rb') as bundle:
    for line in bundle:
        if line == b'\n': break
        if line.startswith(b'-'):
            oid = line[1:].split()[0]
            assert re.fullmatch(b'[0-9a-f]{40}', oid)
            print(oid.decode('ascii'))
PY
    while read -r prerequisite; do
      GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$prerequisite" "$bundle_from" || {
        echo 'existing incremental prerequisite is outside starting history' >&2; return 1;
      }
    done < "$work/prerequisites"
    GIT_NO_LAZY_FETCH=1 git -C "$repo" rev-list --objects --no-object-names "$bundle_from..$new_tip" > "$work/required-objects"
    rm "$work/verify.git/objects/info/alternates"
    GIT_NO_LAZY_FETCH=1 git -C "$work/verify.git" cat-file --batch-check < "$work/required-objects" > "$work/checked-objects"
    if grep -q ' missing$' "$work/checked-objects"; then
      echo 'existing incremental is missing required objects' >&2; return 1
    fi
    rm -f "$work/new.bundle" "$work/existing.bundle"
  else
    (( rc != 0 )) || rm -f "$work/new.bundle"
    return "$rc"
  fi
}
if [[ $base_phase != check ]]; then sha=-; size=0; fi
published_base=; chain_links=0
if (( loaded )); then
  published_base=$(head -1 "$work/chain" | cut -d ' ' -f2)
  chain_links=$(( $(wc -l < "$work/chain") - 1 ))
fi
if [[ $mode == --base || $old_tip != "$new_tip" ]] || (( chain_links > 1 )); then
  revisions=(refs/heads/main)
  [[ $mode == --base ]] || revisions=("$published_base..refs/heads/main")
  bundle_kind=${mode#--}; bundle_from=$published_base
  make_bundle
fi
# Full packing/uploading can span several timer ticks. Reload the published chain now,
# and bridge from this base to fresh main if hz1 advanced during the build. Never rebuild the base.
base_tip=$new_tip; base_sha=$sha; base_size=$size
for publish_attempt in 1 2 3; do
  if [[ $mode == --base ]]; then
    load_manifest
    if (( loaded )); then
      published_base=$(head -1 "$work/chain" | cut -d ' ' -f2)
      GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$published_base" "$base_tip" 2>/dev/null || {
        echo 'oma-mirror: refusing an older or divergent base tip' >&2; exit 1;
      }
      old_tip=$(tail -1 "$work/chain" | cut -d ' ' -f2)
      if ! GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$old_tip" "$new_tip" 2>/dev/null; then
        fetch_flags=(--no-filter); fetch_cap=600
        fetch_main
        GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$base_tip" "$new_tip"
        GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$old_tip" "$new_tip"
        git -C "$repo" update-ref refs/heads/main "$new_tip"
      fi
    fi
    if [[ $new_tip != "$base_tip" ]]; then
      revisions=("$base_tip..refs/heads/main"); bundle_kind=incremental; bundle_from=$base_tip
      make_bundle
    fi
  fi
  if [[ $OMA_MIRROR_STORE == dir ]]; then
    python3 -I "$here/mirror_artifact.py" space "$work/manifest.json" manifest
  fi
  python3 -I - "$work/old.json" "$mode" "$new_tip" "$sha" "$size" "$fetched_now" "$base_tip" "$base_sha" "$base_size" > "$work/manifest.json" <<'PY'
import json, pathlib, sys
old, mode, tip, sha, size, now, base_tip, base_sha, base_size = sys.argv[1:]
def link(start):
    return {'from': start, 'to': tip, 'url': f'inc/{start[:12]}-{tip[:12]}.bundle',
            'sha256': sha, 'size': int(size)}
if mode == '--base':
    m = dict(base=dict(url=f'base/{base_sha}.bundle', sha256=base_sha, tip=base_tip, size=int(base_size)), chain=[])
    if tip != base_tip:
        m['chain'].append(link(base_tip))
else:
    m = json.loads(pathlib.Path(old).read_text())
    if sha != '-':
        m['chain'] = [link(m['base']['tip'])]
m.update(created_at=now, fetched_at=now, failures=0)
print(json.dumps(m))
PY
  validate_manifest "$work/manifest.json" > "$work/new-chain"
  printf '%s\n' "$new_tip" > "$work/last-tip"; mv -f "$work/last-tip" "$OMA_MIRROR_STATE/last-tip"
  record_incrementals "$work/new-chain"
  publishing=1
  publish_rc=0
  put "$work/manifest.json" manifest.json "$(sha256sum "$work/manifest.json" | cut -d ' ' -f1)" || publish_rc=$?
  (( publish_rc != 0 )) || break
  # Retry only a definite CAS rejection, never an ambiguous transport failure.
  [[ $mode == --base && $publish_rc == 18 && $publish_attempt -lt 3 ]] || exit "$publish_rc"
  echo "oma-mirror: manifest changed; retrying base publication ($publish_attempt/3)" >&2
done
printf '0\n' > "$work/failures"; mv -f "$work/failures" "$OMA_MIRROR_STATE/failures"
# Revisit durable records on every confirmed publication, including unchanged ticks.
# Start grace only after confirmed supersession, including adoption of another host's base.
record_incrementals "$work/new-chain" confirmed
prune_now=$(date +%s)
for record in "$OMA_MIRROR_STATE"/published-incrementals/*.record; do
  [[ -f $record ]] || continue
  read -r version superseded_at from to old_sha old_size old_url < "$record"
  [[ $version == v2 && $superseded_at =~ ^[0-9]{1,12}$ && $from =~ ^[0-9a-f]{40}$ && $to =~ ^[0-9a-f]{40}$ ]] || continue
  [[ $old_url == "inc/${from:0:12}-${to:0:12}.bundle" ]] || continue
  (( prune_now - superseded_at > OMA_MIRROR_KEEP_PREVIOUS_SECONDS )) || continue
  # A later base can reuse a bridge at/ahead of this tip. Keep the existing ancestry guards.
  if [[ $mode == --base ]]; then
    GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$to" "$base_tip" || continue
  else
    [[ $to != "$new_tip" ]] || continue
    GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$to" "$new_tip" || continue
  fi
  if grep -Fq " $old_url" "$work/new-chain"; then continue; fi
  prune_rc=0
  remove_incremental "$old_url" || prune_rc=$?
  if (( prune_rc == 0 )); then rm -f "$record"
  elif (( prune_rc != 2 )); then echo "oma-mirror: deferred pruning $old_url" >&2; fi
done
python3 -I - "$work/manifest.json" "$OMA_MIRROR_MAX_MB" <<'PY'
import json, sys
chain = json.load(open(sys.argv[1]))['chain']
if sum(b['size'] for b in chain) > int(sys.argv[2]) * 1024**2:
    print('oma-mirror: next base due')
PY
bytes=$size
if [[ $mode == --base && $new_tip != "$base_tip" ]]; then bytes=$(( base_size + size )); fi
echo "oma-source=producer result=ok mode=$mode store=$OMA_MIRROR_STORE tip=$new_tip bytes=$bytes failures=0 seconds=$(( SECONDS - start ))"
