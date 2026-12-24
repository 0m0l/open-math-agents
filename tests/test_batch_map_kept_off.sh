#!/usr/bin/env bash
# OFF acceptance and head I/O must match main, even without coverage/history.
# The baseline writes real v3 lists; no handcrafted .exact or kept entries.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0 GIT_ALLOW_PROTOCOL=file
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE=2026-12-01T00:00:00Z GIT_COMMITTER_DATE=2026-12-01T00:00:00Z
export REPO=o/r BATCH_MAP_MAIN_TRIES=1 BATCH_MAP_RETRY_SLEEP=0 BATCH_HEADS_SHARE=0 BATCH_MAP_SHARE=0
export BATCH_MAP_REST=0 BATCH_MAP_WHOLE_MAX=0
unset ROOT GITHUB_TOKEN GH_TOKEN BATCH_MAIN_REF BATCH_MAP_REST_MAIN_JOB GIT_NO_LAZY_FETCH GIT_ALTERNATE_OBJECT_DIRECTORIES
export OFF_REAL_GIT=$(command -v git)
lib=${BATCH_MAP_OFF_LIB:-$here/tools/batch_lib.sh}
fail() { echo "FAIL OFF equivalence: $*" >&2; exit 1; }
# The baseline is main before this change (eaf0faf), pinned: HEAD~1 moves once this is merged.
OFF_BASE_COMMIT=${BATCH_MAP_OFF_BASE_COMMIT:-eaf0faf9529827ddade49cdf0e4f74dfd76e647a}
if [[ -n ${BATCH_MAP_OFF_BASE_LIB:-${BATCH_MAP_BASE_LIB:-}} ]]; then
  cp "${BATCH_MAP_OFF_BASE_LIB:-$BATCH_MAP_BASE_LIB}" "$T/base.sh"
elif ! GIT_NO_LAZY_FETCH=1 "$OFF_REAL_GIT" -C "$here" show "$OFF_BASE_COMMIT:tools/batch_lib.sh" > "$T/base.sh" 2> /dev/null; then
  echo "SKIP OFF equivalence: baseline $OFF_BASE_COMMIT not in this checkout (shallow?); set BATCH_MAP_OFF_BASE_LIB"; exit 0
fi
mkdir -p "$T/bin" "$T/src/.github"
cat > "$T/bin/git" <<'WRAP'
#!/usr/bin/env bash
case " $* " in *https:*|*http:*|*ssh:*) exit 99 ;; esac
case " $* " in
  *' fetch '*)
    [[ " $* " == *refs/pull/* ]] && kind=heads || kind=main
    echo "$kind" >> "$OFF_IO.fetches"
    if [[ ${OFF_REFUSE:-0} == 1 ]]; then echo 'fatal: HTTP 429 (fixture)' >&2; exit 128; fi ;;
  *' log -m '*|*' diff --name-only '*)
    # Ignore clone paths, but compare the actual path-read command and objects.
    printf '%s\n' "${*:3}" >> "$OFF_IO.reads"
    [[ ${OFF_NO_PATH_READS:-0} == 0 ]] || exit 99 ;;
esac
exec "$OFF_REAL_GIT" "$@"
WRAP
printf '#!/bin/sh\nexit 99\n' > "$T/bin/gh"; cp "$T/bin/gh" "$T/bin/curl"
chmod +x "$T/bin/"*; export PATH="$T/bin:$PATH"
g() { "$OFF_REAL_GIT" -C "$T/src" "$@"; }
commit() { g add -A; g commit -qm "$1"; }
clone() {
  "$OFF_REAL_GIT" clone -q --no-local --single-branch --branch "$2" "$T/src" "$T/$1"
  "$OFF_REAL_GIT" -C "$T/$1" update-ref refs/remotes/origin/main HEAD
}
g init -qb main
printf 'off\n' > "$T/src/.github/batch-map-rest-main"
echo base > "$T/src/base"; commit A; A=$(g rev-parse HEAD)
clone seed-root main
echo main > "$T/src/main-file"; commit K; K=$(g rev-parse HEAD)
clone seed-off main
g checkout -qb absent
g rm -q .github/batch-map-rest-main; commit absent
clone seed-absent absent
for n in 101 102 103; do
  g checkout -qb "batch$n" "$A"
  echo first > "$T/src/file$n"; commit "first$n"
  if [[ $n != 101 ]]; then echo second >> "$T/src/file$n"; commit "second$n"; fi
  g update-ref "refs/pull/$n/head" HEAD
  printf '%s alice 2026-12-01T00:00:00Z\n' "$n" >> "$T/three.q"
done
# This batch incorporates K. Its endpoint against K omits main-file, whereas
# per-parent coverage includes it: the real .whole writer must record "no".
g checkout -qb merge-main "$A"
echo own > "$T/src/own"; commit own
g merge -q --no-ff -m merge-main "$K"; M=$(g rev-parse HEAD)
g update-ref refs/pull/201/head "$M"
printf '201 alice 2026-12-01T00:00:00Z\n' > "$T/merge.q"
g checkout -q main
echo later > "$T/src/later"; commit N; N=$(g rev-parse HEAD)
clone seed-newer main
g checkout -qb enabled
printf 'on\n' > "$T/src/.github/batch-map-rest-main"; commit enabled
clone seed-on enabled
g checkout -q main

new() {
  cp -a "$T/$2" "$T/$1"
  mkdir -p "$T/$1.keep" "$T/$1.out"
  [[ -z ${3:-} ]] || cp -a "$T/$3.keep/." "$T/$1.keep/"
}
map() { # label, library, queue
  local label=$1 library=$2 queue=$3
  : > "$T/$label.fetches"; : > "$T/$label.reads"
  (source "$library"
   _open_heads_publish() { :; }; _open_map_publish() { :; }
   export WS=$T/$label BATCH_MAP_KEEP=$T/$label.keep OFF_IO=$T/$label
   build_open_paths "$T/$queue.q" "$T/$label.out/map") > "$T/$label.stdout" 2> "$T/$label.stderr" ||
    fail "$label: $(cat "$T/$label.stderr")"
}
compare() {
  local suffix
  for suffix in '' .missing .nohead .moved .unheard .heads; do
    cmp "$T/$1.out/map$suffix" "$T/$2.out/map$suffix" || fail "$1/$2 map$suffix"
  done
  if [[ -e $T/$1.out/map.partial ]]; then [[ -e $T/$2.out/map.partial ]] || fail "$2 lost partial"
  else [[ ! -e $T/$2.out/map.partial ]] || fail "$2 gained partial"; fi
  cmp "$T/$1.keep/.exact" "$T/$2.keep/.exact" || fail "$1/$2 exact certificates"
  for suffix in fetches reads; do
    cmp "$T/$1.$suffix" "$T/$2.$suffix" || fail "$1/$2 $suffix differ"
  done
}

for fixture in three merge; do
  new "warm-$fixture" seed-off
  map "warm-$fixture" "$T/base.sh" "$fixture"
  [[ -s $T/warm-$fixture.keep/.exact && ! -s $T/warm-$fixture.out/map.missing ]] || fail "$fixture baseline warmup"
done
# Persist an actual negative coverage record for the baseline's merge list.
(source "$lib"
 export WS=$T/warm-merge OFF_IO=$T/proof
 printf '%s %s\n' "$M" "$K" > "$T/warm-merge.out/map.several"
 _bop_whole_keep "$T/warm-merge.keep" "$T/warm-merge.out/map" ''
 [[ $(cat "$T/warm-merge.keep/.whole") == "$(_bop_whole_record "$T/warm-merge.keep" "$M" "$K" no)" ]]) || fail 'merge-main did not produce negative coverage'

# Both historical ref choices and both OFF spellings have the legacy acceptance.
# The root-only clone also lacks the merge list's base: .exact alone authorizes it.
for seed in off absent root; do
  for ref in setup batch; do
    for fixture in three merge; do
      for version in base current; do
        label=$fixture-$seed-$ref-$version
        new "$label" "seed-$seed" "warm-$fixture"
        if [[ $ref == batch ]]; then
          "$OFF_REAL_GIT" -C "$T/$label" update-ref refs/batch/main HEAD
        fi
        while read -r sha _; do
          ! "$OFF_REAL_GIT" -C "$T/$label" cat-file -e "$sha" 2>/dev/null || fail 'cold clone contains head'
        done < "$T/warm-$fixture.keep/.exact"
        library=$T/base.sh; [[ $version != current ]] || library=$lib
        OFF_REFUSE=1 OFF_NO_PATH_READS=1 map "$label" "$library" "$fixture"
        count=3; [[ $fixture != merge ]] || count=1
        [[ ! -s $T/$label.out/map.missing && $(wc -l < "$T/$label.out/map") == "$count" ]] || fail "$label: expected $count/$count kept, got $(cat "$T/$label.out/map.missing") unread"
        grep -q "$count heads from the kept file lists, 0 read now" "$T/$label.stderr" || fail "$label reread heads"
        [[ $(cat "$T/$label.fetches") == main && ! -s $T/$label.reads ]] || fail "$label extra reads/fetches"
      done
      compare "$fixture-$seed-$ref-base" "$fixture-$seed-$ref-current"
    done
  done
done
echo 'OFF = main eaf0faf: three batches (1/2/2 commits) read 3/3; merge-main negative proof read 1/1; no head reads/fetches'

# This is still main's acceptance rule, not unconditional cache reuse. Without
# .exact, a base equal to or missing from old main must be read again (and fail
# here because Git refuses). Compare those attempts and unread/moved results too.
for seed in off root; do
  for version in base current; do
    label=uncertified-$seed-$version
    new "$label" "seed-$seed" warm-merge
    : > "$T/$label.keep/.exact"
    library=$T/base.sh; [[ $version != current ]] || library=$lib
    OFF_REFUSE=1 OFF_NO_PATH_READS=1 map "$label" "$library" merge
    [[ $(cat "$T/$label.out/map.missing") == 201 && ! -s $T/$label.out/map ]] || fail "$label accepted an uncertified list"
  done
  compare "uncertified-$seed-base" "uncertified-$seed-current"
done

# Fresh maps also perform no coverage reads or opportunistic head fetches OFF,
# even at the default WHOLE_MAX, with a main-only clone and warmed file lists.
for fixture in three merge; do
  for version in base current; do
    label=fresh-$fixture-$version
    new "$label" seed-off "warm-$fixture"
    library=$T/base.sh; [[ $version != current ]] || library=$lib
    BATCH_MAP_WHOLE_MAX=100 OFF_NO_PATH_READS=1 map "$label" "$library" "$fixture"
  done
  compare "fresh-$fixture-base" "fresh-$fixture-current"
done
# A fresh writer still produces main's lists, without extra coverage reads.
new writer seed-off
map writer "$lib" three
compare warm-three writer
[[ ! -e $T/writer.keep/.whole ]] || fail 'OFF writer produced coverage proofs'
for file in "$T/warm-three.keep"/[0-9a-f]*; do
  cmp "$file" "$T/writer.keep/${file##*/}" || fail 'OFF writer entry differs'
done

# A successful older Git answer is still fresh in OFF mode, as on main. In
# particular, mb == fetched main needs no .exact, even with newer origin/main.
g update-ref refs/heads/main "$K"
for version in base current; do
  label=older-answer-$version
  new "$label" seed-newer warm-merge
  : > "$T/$label.keep/.exact"
  library=$T/base.sh; [[ $version != current ]] || library=$lib
  OFF_NO_PATH_READS=1 map "$label" "$library" merge
  [[ ! -s $T/$label.out/map.missing && $(wc -l < "$T/$label.out/map") == 1 ]] || fail "$label rejected fresh list without .exact"
  [[ $(cat "$T/$label.fetches") == main && ! -s $T/$label.reads ]] || fail "$label reread head"
done
compare older-answer-base older-answer-current
g update-ref refs/heads/main "$N"

# ON remains fail closed. With no .whole or head objects, only the single-commit
# entry is reusable. A negative merge-main proof cannot authorize endpoint reuse.
for fixture in three merge; do
  new "on-$fixture" seed-on "warm-$fixture"
  OFF_REFUSE=1 map "on-$fixture" "$lib" "$fixture"
  if [[ $fixture == three ]]; then
    [[ $(sort -n "$T/on-three.out/map.missing" | paste -sd' ' -) == '102 103' && $(wc -l < "$T/on-three.out/map") == 1 ]] || fail 'ON accepted unproved multi-commit lists'
  else
    [[ $(cat "$T/on-merge.out/map.missing") == 201 && ! -s $T/on-merge.out/map ]] || fail 'ON accepted negative merge-main proof'
  fi
done
# With complete local history, ON can rebuild that negative endpoint as a union;
# it must include main-file and must not mint a new .exact certificate.
new on-merge-local seed-on warm-merge
"$OFF_REAL_GIT" -C "$T/on-merge-local" fetch -q origin "$M"
OFF_REFUSE=1 map on-merge-local "$lib" merge
[[ ! -s $T/on-merge-local.out/map.missing && $(cut -f1 "$T/on-merge-local.out/map" | sort | paste -sd' ' -) == 'main-file own' ]] || fail 'ON local merge union omitted paths'
[[ $(head -n1 "$T/on-merge-local.keep/$M") == *' union' ]] || fail 'ON local merge union certified exact'
cmp "$T/warm-merge.keep/.exact" "$T/on-merge-local.keep/.exact" || fail 'ON stale merge rewrote exact certificate'
echo 'ON unchanged: unproved multi-commit lists stay unread; merge-main is unread cold, or rebuilt as a union with complete local history'
