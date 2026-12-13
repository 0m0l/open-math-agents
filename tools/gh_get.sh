# gh_get PATH OUT [JQ_PREDICATE]: publish one validated GitHub GET response
# atomically. Retry transient transport errors and malformed responses in place.
gh_get() {
  local path=$1 out=$2 shape=${3:-'type == "object" or type == "array"'}
  local try pause=${GH_GET_PAUSE:-2} part err="" status
  [[ $pause =~ ^[0-5]$ ]] || pause=2
  part=$(mktemp "$out.part.XXXXXX") || return 1
  for try in 1 2 3; do
    # Invoke gh via Bash so an exported runner wrapper can still rotate its token.
    if err=$(timeout -k 1 15 bash -c 'gh "$@"' _ api "$path" 2>&1 > "$part"); then
      if jq -es "length == 1 and (.[0] | ($shape))" "$part" >/dev/null 2>&1; then
        if mv -f -- "$part" "$out"; then return 0; fi
        err="could not publish GitHub response to $out"
        break
      fi
      err="invalid, truncated or unexpected JSON from gh api $path"
    elif [[ -z $err ]]; then
      err="GitHub read failed or timed out: $path"
    fi
    if [[ $err =~ HTTP[[:space:]]+(4[0-9][0-9]) ]]; then
      status=${BASH_REMATCH[1]}
      # The dispatcher can come back later on rate limits. Preserve a definite
      # 404 for the worker's separate gone-PR checks.
      [[ $status == 408 ]] || break
    fi
    if (( try < 3 && pause > 0 )); then sleep "$((try * pause))"; fi
  done
  rm -f -- "$part"
  printf '%s\n' "$err" >&2
  return 1
}

# Read raw bytes at the requested revision. Contents JSON can have no inline
# data for large files. Compare with the diff/tree blob before publishing, so
# a moved head, a dereferenced link or a truncated body never reaches lint.
gh_checked_file() {
  local ref=$1 path=$2 blob=$3 out=$4 part
  [[ $blob =~ ^[0-9a-f]{40}$ ]] || return 1
  part=$(mktemp "$out.part.XXXXXX") || return 1
  if gh api -H 'Accept: application/vnd.github.raw+json' "repos/$REPO/contents/$path?ref=$ref" > "$part" &&
     [[ -s $part && $(git hash-object --no-filters -- "$part") == "$blob" ]] &&
     mv -f -- "$part" "$out"; then return 0; fi
  rm -f -- "$part"
  return 1
}
