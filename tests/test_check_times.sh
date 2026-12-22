#!/usr/bin/env bash
# Each check's times in the logs, and nothing else changed. tools/check.sh prints one `check times:` line on standard
# error at every exit (the phases it reached, then its total), its verdict and exit status as before; tools/batch_check.sh
# sandbox() adds wall time, and CPU and peak memory from GNU time run INSIDE the sandbox around check.sh (here the stub
# bubblewrap plays it: the file it writes, its exit status, 128 + the signal when one ended the check), and still reads
# the check's exit status exactly (137 under the memory cap is "out of memory"); it takes check.sh's phases from the
# sandbox's log, where the submission can forge lines, only as known names and bounded values, and never its wall or the
# lint it timed itself; GNU time's figures only bounded; a check with no verdict leaves the end of its log ($W/tail,
# one printable line, check times lines left out); `commit` prints the lines on standard error and one verdict line on
# standard output; the worker logs them with the pull request. Under OMA_NO_LOCAL_CHECKS=1 both refuse to start.
# No Lean and no bubblewrap here: stubs.
# Run: bash tests/test_check_times.sh
set -uo pipefail
unset CHECK_MEM_ALONE
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }

# --- tools/check.sh: a repository with a stub lint, a pinned formal-conjectures, a stub Lean ----------------------------
mkdir -p "$T/repo/tools" "$T/repo/data" "$T/repo/proofs" "$T/bin"
cp "$repo/tools/check.sh" "$repo/tools/oma_guard.lean" "$T/repo/tools/"; : > "$T/repo/tools/oma_stage.lean"
git init -q "$T/fc" && git -C "$T/fc" -c user.name=t -c user.email=t@t commit -q --allow-empty -m pin && : > "$T/fc/lakefile.toml"
jq -n --arg c "$(git -C "$T/fc" rev-parse HEAD)" '{meta: {upstreamCommit: $c}}' > "$T/repo/data/catalog.json"
echo 'theorem OMA.solution : True := trivial' > "$T/repo/proofs/x.lean"
cat > "$T/repo/tools/lint.py" <<'EOF'
import json, os, sys
if os.environ.get("LINT_FAIL"):
    print(json.dumps({"ok": False, "file": sys.argv[1], "errors": ["stub lint error"]})); sys.exit(1)
print(json.dumps({"ok": True, "file": sys.argv[1], "errors": [], "type": "proof", "theorem": "OMA.solution",
                  "target": "type_of% @Foo.bar", "imports": os.environ.get("IMPORTS", "Mathlib")}))
EOF
# `lake build` exits $BUILD_RC; `lake env lean --json ... <file>` answers as Lean does (the statement guard's ok two
# lines before the last, the marker on the line before the last, the axiom report on the last line) and exits $LEAN_RC. `lean --run tools/oma_stage.lean` stages nothing.
cat > "$T/bin/lake" <<'EOF'
#!/usr/bin/env bash
[[ $1 == build ]] && exit "${BUILD_RC:-0}"
src=${!#}; n=$(( $(wc -l < "$src") )); nonce=$(grep -o 'OMA_AUDIT_[0-9a-f]*' "$src" | tail -n 1)
msg() { jq -nc --arg d "$1" --arg f "$src" --argjson l "$2" '{caption: "", data: $d, fileName: $f, pos: {line: $l, column: 0}, severity: "information"}'; }
msg "OMA guard: ok" $((n - 2)); msg "$nonce" $((n - 1)); msg "'OMA.solution' does not depend on any axioms" "$n"
exit "${LEAN_RC:-0}"
EOF
cat > "$T/bin/lean" <<'EOF'
#!/usr/bin/env bash
if [[ ${STAGE_429:-} == 1 ]]; then echo "RPC failed; HTTP 429" >&2; exit 1; fi
EOF
chmod +x "$T/bin/lake" "$T/bin/lean"

# name | environment | mode | exit status | verdict: start of the reason | phases in the line
while IFS='|' read -r name env mode want verdict phases; do
  rm -f "$T/v.json"
  (cd "$T/repo" && env $env OMA_FC="$T/fc" PATH="$T/bin:$PATH" bash tools/check.sh proofs/x.lean "$T/v.json" $mode) \
    > "$T/out" 2> "$T/err"; rc=$?
  [[ $rc == "$want" ]] || fail "$name: exit $rc, expected $want ($(cat "$T/err"))"
  got=$(jq -r '(.verdict // "lint ok") + ": " + (.reason // "")' "$T/v.json" 2>/dev/null)
  [[ $got == "$verdict"* ]] || fail "$name: verdict '$got', expected '$verdict...'"
  [[ ! -s $T/out ]] || fail "$name: standard output: $(cat "$T/out")"
  line=$(tail -n 1 "$T/err")
  [[ $line =~ ^check\ times:(\ [a-z]+=[0-9]+\.[0-9]{2})+$ ]] || fail "$name: last line of standard error: $line"
  (( $(grep -c '^check times:' "$T/err") == 1 )) || fail "$name: not one times line"
  [[ $(sed -E 's/^check times: //; s/=[0-9.]+//g' <<< "$line") == "$phases" ]] || fail "$name: phases in '$line', expected '$phases'"
done <<'EOF'
accepted, problem module|IMPORTS=FormalConjectures.Foo||0|accepted: kernel accepted|lint prepare build lean audit total
accepted, merged module|IMPORTS=OMAReductions.Foo||0|accepted: kernel accepted|lint prepare stage build lean audit total
throttled stage|IMPORTS=OMAReductions.Foo OMA_CHECK_GIT_SOURCE=1 STAGE_429=1||2|fault: merged library fetch throttled|lint prepare stage total
accepted, Mathlib only|IMPORTS=Mathlib||0|accepted: kernel accepted|lint prepare lean audit total
does not compile|LEAN_RC=1||1|rejected: does not compile|lint prepare lean audit total
Lean timeout|LEAN_RC=124||1|rejected: timeout: over 30 minutes|lint prepare lean audit total
build fault|IMPORTS=FormalConjectures.Foo BUILD_RC=1||2|fault: could not build imported module|lint prepare build total
lint rejection|LINT_FAIL=1||1|rejected: lint: stub lint error|lint total
batch lint only|IMPORTS=Mathlib|--batch-lint-only|0|lint ok: |lint total
EOF
# --batch-lint-result reads the harness's /work/lint.json: without it, exit 2 and still the line, whose first phase is
# lintread (reading that result; the lint itself ran before, timed by tools/batch_check.sh)
if [[ ! -e /work/lint.json ]]; then
  (cd "$T/repo" && OMA_FC="$T/fc" bash tools/check.sh proofs/x.lean "$T/v.json" --batch-lint-result) 2> "$T/err"; rc=$?
  [[ $rc == 2 && $(tail -n 1 "$T/err") =~ ^check\ times:\ lintread=[0-9.]+\ total=[0-9.]+$ ]] || fail "batch lint result: exit $rc, $(cat "$T/err")"
fi
# no verdict path: the verdict alone on standard output, the line on standard error
(cd "$T/repo" && IMPORTS=Mathlib OMA_FC="$T/fc" PATH="$T/bin:$PATH" bash tools/check.sh proofs/x.lean) > "$T/out" 2> "$T/err"
(( $(wc -l < "$T/out") == 1 )) && jq -e '.verdict == "accepted"' "$T/out" > /dev/null || fail "verdict on standard output: $(cat "$T/out")"
grep -q '^check times: lint=' "$T/err" || fail "no times line with the verdict on standard output"

# --- tools/batch_check.sh sandbox(): bubblewrap, sudo and GNU time are stubs ---------------------------------------------
export BC="$T/bc" WS="$T/ws" OMA_FC="$T/fcb" ELAN_HOME="$T/elan" OMA_TEST_STUB_BWRAP=1
mkdir -p "$BC" "$WS" "$OMA_FC/.lake/packages" "$ELAN_HOME" "$T/sbin"
source <(sed '/^case "\$CMD" in/,$d' "$repo/tools/batch_check.sh")
# The lint sandbox (--batch-lint-only) passes the file after 0.2 s. The check prints check.sh's line (lintread first
# with --batch-lint-result) and ends as $FAKE says: a verdict, an exit status, a signal, a forged times line after the
# real one, or killed before it.
cat > "$T/sbin/bwrap" <<'EOF'
#!/usr/bin/env bash
mode=check timed= file= out=
# the memory cap's probe (tools/batch_check.sh sandbox(), once per job): PROBE_RC says how it ends
[[ ${!#} == /usr/bin/true ]] && exit "${PROBE_RC:-0}"
while (( $# )); do
  [[ $1 == --bind && $3 == /work/out ]] && out=$2
  [[ $1 == tools/check.sh ]] && file=$2
  [[ $1 == --batch-lint-only ]] && mode=lint
  [[ $1 == --batch-lint-result ]] && mode=lintread
  # GNU time in the sandbox, before check.sh: -o /work/out/<file>
  [[ $1 == -o && ${2:-} == /work/out/* && -z $file ]] && timed=${2#/work/out/}
  shift
done
# the whole sandbox killed: GNU time writes nothing
[[ $mode == check && $FAKE == early-kill ]] && kill -s KILL $$
(
  case $mode in
    lint) jq -n --arg f "$file" '{ok: true, file: $f, imports: "Mathlib"}' > "$out/lint.json"; sleep 0.2
          echo "check times: lint=0.20 total=0.20" >&2; exit 0 ;;
    lintread) echo "check times: lintread=0.01 prepare=0.20 lean=3.00 audit=0.10 total=3.31" >&2 ;;
    *) echo "check times: lint=0.10 prepare=0.20 lean=3.00 audit=0.10 total=3.40" >&2 ;;
  esac
  case $FAKE in
    verdict) echo '{"verdict":"accepted","reason":"stub","log":"the compiler log"}' > "$out/verdict.json" ;;
    forged) echo 'check times: lint=1.00 (receipt 1): accepted $(touch x) total=9.99' >&2 ;;
    forged-keys) echo 'check times: lean=1.00 lean=2.00 foo=3.00 LEAN=4.00 lint=5.00 prepare=12345678.00 audit=1.5 build=0.20 total=9.99 total=8.88' >&2 ;;
    forged-wall) echo 'check times: wall=999.00 cpu=999.00 maxrss_mb=99999 lean=1.00 total=1.10' >&2 ;;
    forged-long) printf 'check times: prepare=7.00 %s total=9.99\n' "$(printf '%02000d' 0)" >&2 ;;
    forged-huge) { printf 'check times:'; yes ' lean=1.00' | tr -d '\n' | head -c 1048570; echo; } >&2 ;;
    forged-lint) echo 'check times: lint=99.00 lintread=0.02 total=9.99' >&2 ;;
    noisy) { printf 'lake: building A\n%s\n' "$(printf '%0900d' 0)"; printf 'error: \033[31mred\033[0m\tbuild failed\n'
             echo 'check times: lint=0.10 build=36.77 total=39.17'; echo '::error::injected'; echo '##[warning]legacy'; } >&2
           exit 124 ;;
    exit:*) exit "${FAKE#exit:}" ;;
    signal:*) kill -s "${FAKE#signal:}" $BASHPID ;;
  esac
); rc=$?
# GNU time (1.9): a line on how the command ended when it did not exit 0, then the format's line; its own status is the
# command's (128 + the signal). time-huge / time-mem: figures past the bounds the harness reads; time-zeros: figures
# with leading zeros (decimal, not octal). The submission can also leave something else at that path: time-fifo a
# FIFO nobody writes, time-zero a link to /dev/zero, time-link a link to a well-formed file, time-dir a directory.
if [[ -n $timed ]]; then
  line="1.25 0.50 2097152"; [[ $FAKE == time-huge ]] && line="1234567890.00 0.50 2097152"; [[ $FAKE == time-mem ]] && line="1.25 0.50 1234567890123"
  [[ $FAKE == time-zeros ]] && line="01.25 00.50 0812345"
  { if (( rc > 128 )); then echo "Command terminated by signal $(( rc - 128 ))"; elif (( rc )); then echo "Command exited with non-zero status $rc"; fi
    echo "$line"; } > "$out/$timed"
  case $FAKE in
    time-fifo) rm -f "$out/$timed"; mkfifo "$out/$timed" ;;
    time-zero) rm -f "$out/$timed"; ln -s /dev/zero "$out/$timed" ;;
    time-link) mv "$out/$timed" "$out/elsewhere"; ln -s "$out/elsewhere" "$out/$timed" ;;
    time-dir) rm -f "$out/$timed"; mkdir "$out/$timed" ;;
  esac
fi
exit $rc
EOF
# sudo -n true; sudo -n systemd-run ... -- <command>: the command, in place of the scope
cat > "$T/sbin/sudo" <<'EOF'
#!/usr/bin/env bash
[[ $1 == -n ]] && shift; [[ $1 == true ]] && exit 0
[[ -n ${SUDO_LOG:-} ]] && printf '%s\n' "$*" >> "$SUDO_LOG"
while (( $# )) && [[ $1 != -- ]]; do shift; done; shift; exec "$@"
EOF
printf '#!/usr/bin/env bash\nexit 0\n' > "$T/sbin/systemd-run"
# GNU time's interface (-o FILE -f FORMAT command...): sandbox() only probes it outside (the stub bubblewrap plays it inside)
cat > "$T/sbin/gnu-time" <<'EOF'
#!/usr/bin/env bash
while [[ $1 == -[of] ]]; do [[ $1 == -o ]] && out=$2; shift 2; done
"$@"; rc=$?
{ (( rc == 0 )) || echo "Command exited with non-zero status $rc"; echo "1.25 0.50 2097152"; } > "$out"
exit 0
EOF
chmod +x "$T/sbin/"*
PATH="$T/sbin:$PATH"; touch "$BC/cap.ok"
in_sandbox() {  # $1 FAKE, $2 GNU time, $3 memory cap: the verdict's reason in R, $W/times in TM
  local W="$T/w"; rm -rf "$W"; mkdir -p "$W/root/tools" "$W/out"
  echo proofs/x.lean > "$W/file"; echo '# OMA_FC_TEMPLATE' > "$W/root/tools/check.sh"
  export FAKE=$1 OMA_GNU_TIME=$2 CHECK_MEM=$3
  sandbox "$W" 2> /dev/null; R=$(jq -r .reason "$W/verdict.json"); TM=$(cat "$W/times" 2>/dev/null)
}
phases=' lint=0.10 prepare=0.20 lean=3.00 audit=0.10 total=3.40'
while IFS='|' read -r fake cap reason; do
  for timer in "$T/sbin/gnu-time" "$T/none"; do
    in_sandbox "$fake" "$timer" "$cap"
    [[ $R == "$reason" ]] || fail "$fake, cap '$cap', $timer: reason '$R', expected '$reason'"
    if [[ $timer == */gnu-time ]]; then want="cpu=1.75 maxrss_mb=2048$phases"; else want=${phases# }; fi
    [[ $TM =~ ^wall=[0-9]+\.[0-9]{2}\ (.*)$ && ${BASH_REMATCH[1]} == "$want" ]] || fail "$fake, $timer: times '$TM'"
  done
done <<'EOF'
verdict||stub
exit:0||checker produced no verdict (exit 0)
exit:1||checker produced no verdict (exit 1)
exit:2||checker produced no verdict (exit 2)
exit:124||checker produced no verdict (exit 124)
exit:137||checker produced no verdict (exit 137)
exit:137|6G|checker produced no verdict: out of memory (over 6G)
signal:KILL|6G|checker produced no verdict: out of memory (over 6G)
signal:KILL||checker produced no verdict (exit 137)
signal:TERM||checker produced no verdict (exit 143)
signal:TERM|6G|checker produced no verdict (exit 143)
EOF
# The scope: MemoryMax=CHECK_MEM, no swap, and OOMPolicy=kill (an out-of-memory kill ends the whole scope with SIGKILL,
# 137 = "out of memory"; the default, stop, sent SIGTERM, which timeout relayed and ended with 124 or 143, no verdict).
rm -f "$T/sudo.log"; SUDO_LOG="$T/sudo.log" in_sandbox verdict "$T/none" 6G
grep -qE -- '^systemd-run --quiet --scope -p MemoryMax=6G -p MemorySwapMax=0 -p OOMPolicy=kill --uid=[0-9]+ --gid=[0-9]+ -- timeout -k 30 3400 bwrap ' "$T/sudo.log" ||
  fail "the scope's properties: $(head -c 300 "$T/sudo.log")"
# A CHECK_MEM not of the form <number><K|M|G>: uncapped (systemd-run would refuse every check), said once.
rm -f "$T/sudo.log" "$BC/cap.bad"; SUDO_LOG="$T/sudo.log" in_sandbox verdict "$T/none" 6GB
[[ $R == stub && ! -s $T/sudo.log && -e $BC/cap.bad ]] || fail "a malformed CHECK_MEM: reason '$R', $(head -c 300 "$T/sudo.log" 2>/dev/null)"
# The probe (once per job) runs at a fixed 1G, whichever cap is first (a check alone's 13G, or 6G): its answer is the
# same for both, and the checks that follow get their own cap.
for probe in 0 1; do
  rm -f "$T/sudo.log" "$BC/cap.ok" "$BC/cap.no"; PROBE_RC=$probe SUDO_LOG="$T/sudo.log" in_sandbox verdict "$T/none" 13G
  head -1 "$T/sudo.log" | grep -qE -- '^systemd-run --quiet --scope -p MemoryMax=1G -p MemorySwapMax=0 -p OOMPolicy=kill --uid=[0-9]+ --gid=[0-9]+ -- bwrap .* /usr/bin/true$' ||
    fail "the probe ($probe): $(head -c 400 "$T/sudo.log")"
  if (( probe == 0 )); then  # the scope works: the check runs at its own cap
    [[ -e $BC/cap.ok && $R == stub ]] && sed -n 2p "$T/sudo.log" | grep -qE -- '^systemd-run --quiet --scope -p MemoryMax=13G ' ||
      fail "the probe passed: $R, $(head -c 600 "$T/sudo.log")"
  else  # it does not: uncapped, as on a runner without scopes
    [[ -e $BC/cap.no && $R == stub ]] && ! grep -q 'MemoryMax=13G' "$T/sudo.log" || fail "the probe failed: $R, $(head -c 600 "$T/sudo.log")"
  fi
done
rm -f "$BC/cap.no"; touch "$BC/cap.ok"
# Sizes systemd takes are caps (6.5G, 6291456K, 40%); a malformed one is not.
for cap in 6.5G 6291456K 40%; do
  rm -f "$T/sudo.log"; SUDO_LOG="$T/sudo.log" in_sandbox verdict "$T/none" "$cap"
  grep -qF -- "-p MemoryMax=$cap " "$T/sudo.log" || fail "cap $cap: $(head -c 300 "$T/sudo.log")"
done
# A line forged inside the sandbox (the last one wins over check.sh's) gives only known phase names with at most 7-digit
# seconds, the first of each, from its first 256 bytes, and never wall, cpu or maxrss_mb: wall is measured outside,
# cpu and maxrss_mb come from GNU time's file only. The whole sandbox killed before check.sh's line: wall alone (GNU time
# wrote nothing). A 1 MB line ends the check at once, with no phases.
while IFS='|' read -r fake reason want; do
  for timer in "$T/sbin/gnu-time" "$T/none"; do
    start=$SECONDS; in_sandbox "$fake" "$timer" ""
    w=${want:+ $want}; [[ $timer == */gnu-time && $fake != early-kill ]] && w=" cpu=1.75 maxrss_mb=2048$w"
    [[ $R == "$reason" ]] || fail "$fake, $timer: reason '$R', expected '$reason'"
    [[ $TM =~ ^wall=[0-9]+\.[0-9]{2}(.*)$ && ${BASH_REMATCH[1]} == "$w" ]] || fail "$fake, $timer: times '${TM:0:300}', expected 'wall=...$w'"
    (( SECONDS - start < 20 )) || fail "$fake, $timer: $(( SECONDS - start )) s"
  done
done <<'EOF'
forged|checker produced no verdict (exit 0)|lint=1.00 total=9.99
forged-keys|checker produced no verdict (exit 0)|lint=5.00 build=0.20 lean=1.00 total=9.99
forged-wall|checker produced no verdict (exit 0)|lean=1.00 total=1.10
forged-long|checker produced no verdict (exit 0)|prepare=7.00
forged-huge|checker produced no verdict (exit 0)|
early-kill|checker produced no verdict (exit 137)|
EOF

# --batch-lint-result: the lint ran before, in its own sandbox, which lint_in_sandbox times (lint=); check.sh's first
# phase only reads its result (lintread=), and a lint= printed inside the check's sandbox is not taken.
W="$T/wl"; rm -rf "$W"; mkdir -p "$W/root/tools" "$W/out"; echo '# OMA_FC_TEMPLATE' > "$W/root/tools/check.sh"
lint_in_sandbox "$W" proofs/x.lean || fail "lint in its sandbox: $(cat "$W/lint.log")"
lw=$(cat "$W/lint.wall" 2>/dev/null)
[[ $lw =~ ^[0-9]+\.[0-9]{2}$ ]] && (( 10#${lw/./} >= 20 )) || fail "lint's wall time: '$lw'"
mv "$W/out/lint.json" "$W/lint.json"; echo proofs/x.lean > "$W/file"
while IFS='|' read -r fake want; do
  FAKE=$fake OMA_GNU_TIME="$T/none" CHECK_MEM= sandbox "$W" 2> /dev/null
  [[ $(cat "$W/times") =~ ^wall=[0-9]+\.[0-9]{2}\ (.*)$ && ${BASH_REMATCH[1]} == "$want" ]] ||
    fail "--batch-lint-result, $fake: '$(cat "$W/times")', expected 'wall=... $want'"
done <<EOF
exit:0|lint=$lw lintread=0.01 prepare=0.20 lean=3.00 audit=0.10 total=3.31
forged-lint|lint=$lw lintread=0.02 total=9.99
EOF

# GNU time's figures past their bounds, or no regular file at its path (a submission can write there): no cpu or
# maxrss_mb, the rest as before, at once. Figures with leading zeros are decimal.
for fake in time-huge time-mem time-fifo time-zero time-link time-dir; do
  start=$SECONDS; in_sandbox "$fake" "$T/sbin/gnu-time" ""
  [[ $R == "checker produced no verdict (exit 0)" && $TM =~ ^wall=[0-9]+\.[0-9]{2}\ (.*)$ && ${BASH_REMATCH[1]} == "${phases# }" ]] ||
    fail "$fake: reason '$R', times '$TM'"
  (( SECONDS - start < 4 )) || fail "$fake: $(( SECONDS - start )) s"
done
in_sandbox time-zeros "$T/sbin/gnu-time" ""
[[ $R == "checker produced no verdict (exit 0)" && $TM =~ ^wall=[0-9]+\.[0-9]{2}\ (.*)$ && ${BASH_REMATCH[1]} == "cpu=1.75 maxrss_mb=793$phases" ]] ||
  fail "time-zeros: reason '$R', times '$TM'"
# No verdict: the end of the sandbox's log, one printable line of at most 600 bytes, without check times lines or
# workflow commands ("::", "##"), its lines joined by " | "; a check with a verdict leaves none. The verdict itself is
# unchanged.
in_sandbox noisy "$T/sbin/gnu-time" ""
TL=$(cat "$T/w/tail" 2>/dev/null)
[[ $R == "checker produced no verdict (exit 124)" ]] || fail "noisy: reason '$R'"
[[ ${#TL} -le 600 && $TL == *"build failed | :%3Aerror:%3Ainjected | #%23[warning]legacy | " && $TL != *"check times"* &&
   $TL != *"::"* && $TL != *"##"* && $TL != *$'\033'* && $TL != *$'\t'* && $TL != *$'\n'* && $TL =~ ^[[:print:]]+$ ]] ||
  fail "noisy: tail '$TL'"
[[ $TM == *" build=36.77 total=39.17" && $TM == *"cpu=1.75 maxrss_mb=2048"* ]] || fail "noisy: times '$TM'"
in_sandbox verdict "$T/sbin/gnu-time" ""
[[ ! -e $T/w/tail ]] || fail "a verdict leaves no tail: '$(cat "$T/w/tail")'"
in_sandbox exit:2 "$T/none" ""
[[ $(cat "$T/w/tail" 2>/dev/null) == "" ]] || fail "no log lines but check times: tail '$(cat "$T/w/tail")'"

# --- commit: one verdict line on standard output, the times on standard error ------------------------------------------
prepare() { rm -rf "$1"; mkdir -p "$1/root/tools" "$1/out"; echo proofs/x.lean > "$1/file"; echo '# OMA_FC_TEMPLATE' > "$1/root/tools/check.sh"; return 1; }
FAKE=verdict OMA_GNU_TIME="$T/sbin/gnu-time" CHECK_MEM= commit_check "$T/wc" 7 abc > "$T/out" 2> "$T/err"
[[ $(cat "$T/out") == '{"verdict": "accepted", "reason": "stub"}' ]] || fail "commit output: $(cat "$T/out")"
[[ $(cat "$T/err") =~ ^check\ times:\ wall=[0-9.]+\ cpu=1\.75\ maxrss_mb=2048\ lint=0\.10 ]] || fail "commit times: $(cat "$T/err")"
FAKE=noisy OMA_GNU_TIME="$T/sbin/gnu-time" CHECK_MEM= commit_check "$T/wc" 7 abc > "$T/out" 2> "$T/err"
[[ $(jq -r .reason "$T/out") == "checker produced no verdict (exit 124)" ]] && (( $(wc -l < "$T/out") == 1 )) ||
  fail "commit, no verdict: $(cat "$T/out")"
[[ $(sed -n 1p "$T/err") == "check times: wall="* && $(sed -n 2p "$T/err") == "check tail: "*"error:%3Ainjected | #%23[warning]legacy | " ]] &&
  (( $(wc -l < "$T/err") == 2 )) ||
  fail "commit, no verdict, standard error: $(cat "$T/err")"
prepare() { rm -rf "$1"; mkdir -p "$1"; echo '{"verdict":"rejected","reason":"decided before compiling"}' > "$1/verdict.json"; return 0; }
commit_check "$T/wc" 7 abc > "$T/out" 2> "$T/err"
[[ $(jq -r .reason "$T/out") == "decided before compiling" && ! -s $T/err ]] || fail "no check, no times: $(cat "$T/out" "$T/err")"

# --- the worker logs each check's line with its pull request: the shared lane's and the one checked again alone --------
(
  export BC="$T/worker" SHARD=1 LANES=2 GITHUB_RUN_ID=0; mkdir -p "$BC"; touch "$BC/done.tsv"
  git() { case "$3" in fetch|checkout|ls-remote) return 0 ;; *) return 1 ;; esac; }
  describe() { :; }; sleep() { command sleep 0.03; }
  pick() { (( $1 == 0 )) && echo '5 head5aaaaaaaa merge5'; }
  prepare() { rm -rf "$1"; mkdir -p "$1"; return 1; }
  sandbox() {  # the lane's check runs out of time; alone, it passes
    echo "$1 ${CHECK_MEM-unset}" >> "$BC/mem"
    if [[ $1 == "$BC/w0" ]]; then echo '{"verdict":"accepted"}' > "$1/verdict.json"; echo 'wall=1.00 total=0.90' > "$1/times"
    else echo '{"verdict":"rejected","reason":"timeout: over 30 minutes"}' > "$1/verdict.json"; echo 'wall=2.00 total=1.90' > "$1/times"; fi
  }
  record() { touch "$BC/stop"; }
  BATCH_DEADLINE=$(( $(date +%s) + 10 ))
  export CHECK_MEM=6G; worker > "$BC/log" 2>&1
  grep -E '#5 head5aaaaa check times: |checking again alone' "$BC/log" | sed -E 's/^[0-9:]+ //' > "$BC/got"
  printf '%s\n' '#5 head5aaaaa check times: wall=2.00 total=1.90' '#5 head5aaaaa: checking again alone, at the memory limit of a check alone' \
    '#5 head5aaaaa check times: wall=1.00 total=0.90' | diff -u - "$BC/got" &&
  # (the lane's check: CHECK_MEM; the one alone: CHECK_MEM_ALONE, 13G by default)
  [[ $(sed -E "s|^$BC/||" "$BC/mem" | tr '\n' ' ') == "w1 6G w0 13G " && $CHECK_MEM == 6G ]] || { echo "memory caps: $(cat "$BC/mem"), after: $CHECK_MEM"; false; }
) || fail "worker log: $(tail -n 20 "$T/worker/log")"

# --- OMA_NO_LOCAL_CHECKS=1 (a rented runner's own switch, from its environment): tools/check.sh and tools/batch_check.sh
# refuse to start, whatever the mode: exit 9, the one message, nothing else (no lint, no Lean, no verdict, no times
# line, no work directory). 0: as above.
for v in 1 yes; do
  rm -f "$T/v.json"
  (cd "$T/repo" && OMA_NO_LOCAL_CHECKS=$v IMPORTS=Mathlib OMA_FC="$T/fc" PATH="$T/bin:$PATH" bash tools/check.sh proofs/x.lean "$T/v.json") > "$T/out" 2> "$T/err"; rc=$?
  [[ $rc == 9 && ! -e $T/v.json && ! -s $T/out && $(cat "$T/err") == "OMA_NO_LOCAL_CHECKS=1: tools/check.sh refuses to start: no Lean check on this runner" ]] ||
    fail "OMA_NO_LOCAL_CHECKS=$v: check.sh ran: exit $rc, $(cat "$T/out" "$T/err")"
  for cmd in commit worker once publish stop early discover ""; do
    rm -rf "$T/nl"
    OMA_NO_LOCAL_CHECKS=$v BC="$T/nl/bc" WS="$T/nl/ws" bash "$repo/tools/batch_check.sh" $cmd "$T/nl/w" 7 abc > "$T/out" 2> "$T/err"; rc=$?
    [[ $rc == 9 && ! -e $T/nl && ! -s $T/out && $(cat "$T/err") == "OMA_NO_LOCAL_CHECKS=1: tools/batch_check.sh refuses to start: no Lean check on this runner" ]] ||
      fail "OMA_NO_LOCAL_CHECKS=$v: batch_check.sh ${cmd:-(no mode)} ran: exit $rc, $(cat "$T/out" "$T/err")"
  done
done
rm -f "$T/v.json"
(cd "$T/repo" && OMA_NO_LOCAL_CHECKS=0 IMPORTS=Mathlib OMA_FC="$T/fc" PATH="$T/bin:$PATH" bash tools/check.sh proofs/x.lean "$T/v.json") > "$T/out" 2> "$T/err"; rc=$?
[[ $rc == 0 ]] && jq -e '.verdict == "accepted"' "$T/v.json" > /dev/null || fail "OMA_NO_LOCAL_CHECKS=0: check.sh did not check: exit $rc, $(cat "$T/err")"

if (( FAILS )); then echo "check times: $FAILS FAILED" >&2; exit 1; fi
echo "check times: all checks passed"
