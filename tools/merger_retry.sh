# Sourceable, no side effects. Every entry point checks the live main switch.
merger_retry_on() { [[ -f "${OMA_RETRY_ROOT:-${ROOT:-${GITHUB_WORKSPACE:-.}}}/base/.github/merger-retry" ]]; }
merger_retry_cmd() {
  local root=${OMA_RETRY_ROOT:-${ROOT:-${GITHUB_WORKSPACE:-.}}}
  OMA_RETRY_ROOT="$root" python3 -I "$root/base/tools/merger_retry.py" "$@"
}
merger_retry_tick() (
  merger_retry_on || exit 0
  # One dispatcher; worker enqueues and snapshots use a separate short lock.
  exec 8> "$ROOT/merger-retry-dispatch.lock"
  flock -n 8 || exit 0
  local key now last=0 deferred
  now=$(date -u +%s)
  [[ ! -r "$ROOT/merger-retry-tick" ]] || read -r last < "$ROOT/merger-retry-tick" || last=0
  [[ $last =~ ^[0-9]+$ ]] || last=0
  (( now - last >= 60 )) || exit 0
  echo "$now" > "$ROOT/merger-retry-tick"
  # All CLI invocations share this monotonic budget, not a fresh network
  # allowance per command. This also bounds state_save's network push. A local
  # unclaimed intent can finish validation or POST on a subsequent tick.
  export OMA_RETRY_DEADLINE
  OMA_RETRY_DEADLINE=$(python3 -I -c 'import time; print(time.monotonic() + 8)')
  for deferred in "$ROOT"/retry-ingest.*; do
    [[ -f $deferred ]] || continue
    python3 -I -c 'import os,time,sys; sys.exit(time.monotonic() >= float(os.environ["OMA_RETRY_DEADLINE"]))' || exit 0
    merger_retry_cmd ingest "$deferred" && rm -f -- "$deferred" || exit 1
  done
  key=$(merger_retry_cmd prepare) || exit 1
  if [[ -n $key ]]; then
    if merger_retry_cmd checkpoint-needed "$key"; then
      # A failed/expired save made no POST. Keep the intent so next tick can
      # checkpoint with its full budget instead of repeating preparation.
      state_save || exit 1
      merger_retry_cmd checkpointed "$key" || exit 1
    else
      [[ $? == 1 ]] || exit 1
    fi
    merger_retry_cmd submit "$key" || exit 1
    # The periodic checkpoint will include the claim/result. An older snapshot
    # is safe on takeover: restore discards all authority to replay an intent.
  fi
  merger_retry_cmd watch >> "$ROOT/watch.txt"
)

merger_retry_download() {  # run id, head, attempt, destination
  local aid
  aid=$(merger_retry_cmd artifact "$1" "$3" "$2") && [[ $aid =~ ^[1-9][0-9]*$ ]] || return 1
  gh api "repos/$REPO/actions/artifacts/$aid/zip" > "$4.zip" && mkdir -p "$4" &&
    unzip -p "$4.zip" pr.txt > "$4/pr.txt" && unzip -p "$4.zip" verdict.json > "$4/verdict.json"
}
