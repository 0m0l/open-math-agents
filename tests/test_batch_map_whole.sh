#!/usr/bin/env bash
# Offline coverage-proof regressions: errors, shallow history and elapsed budgets
# must never turn incomplete history into a persisted .whole certificate.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ALLOW_PROTOCOL=file GIT_TERMINAL_PROMPT=0
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_NO_LAZY_FETCH
source "$here/tools/batch_lib.sh"
fail() { echo "FAIL whole proof: $*" >&2; exit 1; }
git init -q -b main "$T/src"
echo a > "$T/src/a"; git -C "$T/src" add .; git -C "$T/src" commit -qm base
base=$(git -C "$T/src" rev-parse HEAD)
echo b > "$T/src/b"; git -C "$T/src" add .; git -C "$T/src" commit -qm first
echo c > "$T/src/c"; git -C "$T/src" add .; git -C "$T/src" commit -qm second
head=$(git -C "$T/src" rev-parse HEAD)
git clone -q --no-local --depth=1 "$T/src" "$T/shallow"
prepare() {
  mkdir -p "$T/$1.keep"
  WS=$T/src _open_map_entry "$T/$1.keep" "$head" "$base" $'b\nc'
  printf '%s %s\n' "$head" "$base" > "$T/$1.map.several"
  printf '%s refs/pull/1/head\n' "$head" > "$T/$1.map.heads"
}
prepare full
WS=$T/src _bop_whole_keep "$T/full.keep" "$T/full.map" ''
[[ $(cat "$T/full.keep/.whole") == "$(_bop_whole_record "$T/full.keep" "$head" "$base" yes)" ]] || fail 'complete history not certified'
prepare shallow
WS=$T/shallow _bop_whole_keep "$T/shallow.keep" "$T/shallow.map" ''
[[ ! -s $T/shallow.keep/.whole ]] || fail 'shallow history certified'
prepare expired
( _heads_left() { return 1; }; WS=$T/src _bop_whole_keep "$T/expired.keep" "$T/expired.map" '' )
[[ ! -s $T/expired.keep/.whole ]] || fail 'expired budget certified'
prepare error
realgit=$(command -v git); mkdir "$T/bin"
cat > "$T/bin/git" <<'WRAP'
#!/usr/bin/env bash
case " $* " in *' log -m '*) exit 128 ;; esac
exec "$WHOLE_REAL_GIT" "$@"
WRAP
chmod +x "$T/bin/git"
WHOLE_REAL_GIT=$realgit PATH="$T/bin:$PATH" WS=$T/src _bop_whole_keep "$T/error.keep" "$T/error.map" ''
[[ ! -s $T/error.keep/.whole ]] || fail 'failed history read certified'
# A failure is retryable, not a permanent negative coverage result.
prepare error
WS=$T/src _bop_whole_keep "$T/error.keep" "$T/error.map" ''
[[ $(cat "$T/error.keep/.whole") == "$(_bop_whole_record "$T/error.keep" "$head" "$base" yes)" ]] || fail 'failed proof not retried'
echo 'whole proofs: full history certified; shallow/error/expired reads certify nothing; errors retry'

# A positive proof is tied to these exact entry bytes. Editing a path while
# preserving all counts must require the full coverage check again.
git -C "$T/src" checkout -qb map-main "$base"
# Coverage and conservative unions are enabled only by the committed ON switch.
mkdir -p "$T/src/.github"; printf 'on\n' > "$T/src/.github/batch-map-rest-main"
echo main > "$T/src/main"; git -C "$T/src" add .; git -C "$T/src" commit -qm main
main=$(git -C "$T/src" rev-parse HEAD)
valid() {
  WS=$T/src map_main=$main main_old=$main main_tip='' out=$T/validate map_guard=1 \
    _bop_map_valid "$T/$1.keep" "$T/$1.map.heads"
}
[[ $(valid full) == "$head"$'\nok' ]] || fail 'bound proof not reusable'
# One isolated Python process, no Git subprocess per record, and no entry opens
# for negatives/unlisted heads. Audit actual opens without changing the verifier.
python3 -I - "$here" "$T" "$head" "$base" "$main" <<'PY'
import hashlib
import os
import pathlib
import shlex
import subprocess
import sys
import time

here, root, head, base, main = sys.argv[1:]
root = pathlib.Path(root)
kept = root / "scale.keep"
kept.mkdir()
entry = (root / "full.keep" / head).read_bytes()
records = []
for number in range(1, 5001):
    sha = f"{number:040x}"
    (kept / sha).write_bytes(entry)
    payload = f"oma-whole 1 {sha} {base} {base} yes\n".encode() + entry
    digest = hashlib.sha1(f"blob {len(payload)}\0".encode() + payload).hexdigest()
    records.append(f"{sha} {base} {base} yes {digest} oma-whole-end\n")
(kept / ".whole").write_text("".join(records))
heads = root / "scale.map.heads"
heads.write_text("".join(f"{number:040x} refs/pull/{number}/head\n" for number in range(1, 5001)))
(root / "scale.map.several").write_text("")
bindir = root / "verify-bin"
bindir.mkdir()
calls = root / "verify.calls"
opens = root / "verify.opens"
audit = root / "verify-audit.py"
audit.write_text('''import os, pathlib, sys, time
source = sys.stdin.read()
sys.argv[0] = "-"
def audit(event, args):
    if event == "open" and isinstance(args[0], str):
        path = pathlib.Path(args[0])
        if path.parent == pathlib.Path(sys.argv[1]) and len(path.name) == 40:
            with open(os.environ["VERIFY_OPENS"], "a") as log:
                log.write(path.name + "\\n")
sys.addaudithook(audit)
if os.environ.get("VERIFY_STALL"):
    print("partial verification must not escape", flush=True)
    time.sleep(30)
exec(compile(source, "<whole-verifier>", "exec"))
if os.environ.get("VERIFY_EXPIRE"):
    pathlib.Path(os.environ["VERIFY_EXPIRE"]).touch()
''')
wrapper = bindir / "python3"
wrapper.write_text('''#!/usr/bin/env bash
printf '%s\\n' "$*" >> "$VERIFY_CALLS"
[[ $1 == -I && $2 == - ]] || exit 99
shift 2
exec "$VERIFY_PYTHON" -I "$VERIFY_AUDIT" "$@"
''')
wrapper.chmod(0o755)
env = dict(os.environ, PATH=str(bindir) + os.pathsep + os.environ["PATH"],
           VERIFY_PYTHON=sys.executable, VERIFY_AUDIT=str(audit),
           VERIFY_CALLS=str(calls), VERIFY_OPENS=str(opens),
           kept=str(kept), map=str(root / "scale.map"), heads=str(heads),
           WS=str(root / "src"))
source = "source " + shlex.quote(str(pathlib.Path(here) / "tools/batch_lib.sh")) + "\n"

def run(command, extra=None):
    calls.write_text("")
    opens.write_text("")
    start = time.monotonic()
    result = subprocess.run(["bash", "-c", source + command], env=env | (extra or {}),
                            text=True, capture_output=True, timeout=8)
    elapsed = time.monotonic() - start
    assert result.returncode == 0, (command, result.stderr, result.stdout)
    return result.stdout, elapsed

output, elapsed = run('_bop_whole_records "$kept" "$(( $(date +%s) + 10 ))"')
assert output == "".join(records), "5,000 bound records were not verified"
assert elapsed < 5, f"5,000 records took {elapsed:.2f}s"
assert len(calls.read_text().splitlines()) == 1, "verification was not one Python pass"
assert len(opens.read_text().splitlines()) == 5000, "entries were not read once"
# Cross-check the fixture against the existing Git-based writer.
output, _ = run(f'_bop_whole_record "$kept" {1:040x} {base} yes')
assert output == records[0], "Git/Python checksum mismatch"
(kept / ".whole").write_text("".join(records * 2))
output, _ = run('_bop_whole_keep "$kept" "$map" ""')
assert (kept / ".whole").read_text() == "".join(records), "duplicates persisted"
assert len(opens.read_text().splitlines()) == 5000, "duplicate entries reopened"

# Include a real listed positive and negative; only the positive is needed by
# _bop_map_valid. All 5,000 other valid positives are unlisted here.
negative_head = "f" * 40
(kept / head).write_bytes(entry)
(kept / negative_head).write_bytes(entry)
positive, _ = run(f'_bop_whole_record "$kept" {head} {base} yes')
negative, _ = run(f'_bop_whole_record "$kept" {negative_head} {base} no')
(kept / ".whole").write_text("".join(records) + positive * 3 + negative * 3)
heads.write_text(f"{head} refs/pull/1/head\n{negative_head} refs/pull/2/head\n")
output, _ = run('_bop_whole_records "$kept" 0 "$heads"')
assert output == positive and opens.read_text().splitlines() == [head], "filtering/dedup failed"
output, _ = run('_bop_whole_records "$kept"')
assert negative in output, "keeper lost a bound negative"
map_command = f'map_main={main}; main_old={main}; main_tip=""; out="$map"; _bop_map_valid "$kept" "$heads"'
output, _ = run(map_command)
assert output == head + "\nok\n", ("map lost the positive", output)
assert opens.read_text().splitlines() == [head], "map verified unnecessary records"

# Every earliest deadline is checked before launching Python, for direct,
# keeper and stale-map callers. The keeper's own expired budget is also tested.
before = (kept / ".whole").read_bytes()
for bound in ('hdl=1', 'lease_until=1', 'lease_until() { echo 1; }',
              '_bop_validation_until=1', 'deadline=1'):
    for command in ('if _bop_whole_records "$kept"; then exit 9; fi',
                    '_bop_whole_keep "$kept" "$map" ""', map_command):
        output, _ = run('hdl=$(( $(date +%s) + 600 )); ' + bound + '; ' + command)
        assert not output and not calls.read_text() and not opens.read_text(), (bound, command)
        assert (kept / ".whole").read_bytes() == before, "expired caller updated .whole"
        transient = root / "scale.map.whole"
        assert not transient.exists() or not transient.read_bytes(), "expired keeper retained a partial set"
output, _ = run('_heads_left() { return 1; }; _bop_whole_keep "$kept" "$map" ""')
assert not calls.read_text(), "keeper verified before checking its budget"
# No external deadline: advance the clock past the keeper's own 60s end.
output, _ = run('date() { if [[ -e "$map.clock" ]]; then echo 1061; else touch "$map.clock"; echo 1000; fi; }; '
                '_bop_whole_keep "$kept" "$map" ""')
assert not calls.read_text() and (kept / ".whole").read_bytes() == before, "keeper ignored its 60s end"

# A verifier that emits partial output and hangs is killed within the caller's
# remaining budget. Neither reader output nor persistent coverage may escape.
output, elapsed_timeout = run('hdl=$(( $(date +%s) + 8 )); '
                             'if _bop_whole_records "$kept"; then exit 9; fi', {"VERIFY_STALL": "1"})
assert not output and calls.read_text() and elapsed_timeout < 6, "timeout leaked partial records"
output, _ = run('hdl=$(( $(date +%s) + 8 )); _bop_whole_keep "$kept" "$map" ""', {"VERIFY_STALL": "1"})
assert not output and not (root / "scale.map.whole").read_bytes(), "keeper timeout did not fail closed"
assert (kept / ".whole").read_bytes() == before, "timeout replaced persisted coverage"
# Successful Python output is also discarded when the live lease expires
# during the pass (the subprocess itself still exits successfully).
expiry = root / "verify.expired"
for command in ('if _bop_whole_records "$kept"; then exit 9; fi',
                '_bop_whole_keep "$kept" "$map" ""', map_command):
    expiry.unlink(missing_ok=True)
    output, _ = run('lease_until() { if [[ -e "$VERIFY_EXPIRE" ]]; then echo 1; '
                    'else echo "$(( $(date +%s) + 600 ))"; fi; }; ' + command,
                    {"VERIFY_EXPIRE": str(expiry)})
    assert expiry.exists() and calls.read_text() and not output, "expired result was published"
    assert (kept / ".whole").read_bytes() == before, "mid-pass expiry updated .whole"
    assert not (root / "scale.map.whole").read_bytes(), "mid-pass expiry retained records"
print(f"whole scale: 5,000 records in {elapsed:.3f}s; one pass; duplicates, filtering and deadlines PASS")
PY
sed 's/^b$/not-b/' "$T/full.keep/$head" > "$T/changed"; mv "$T/changed" "$T/full.keep/$head"
[[ $(valid full) == ok ]] || fail 'proof survived changed entry bytes'

# Delete/restore: the endpoint lists q alone but the history touches a too.
git -C "$T/src" checkout -qb restore "$base"
git -C "$T/src" rm -q a; echo q > "$T/src/q"; git -C "$T/src" add .; git -C "$T/src" commit -qm delete
echo a > "$T/src/a"; git -C "$T/src" add .; git -C "$T/src" commit -qm restore
restore=$(git -C "$T/src" rev-parse HEAD)
mkdir "$T/restore.keep"
WS=$T/src _open_map_entry "$T/restore.keep" "$restore" "$base" q
printf '%s %s\n' "$restore" "$base" > "$T/restore.map.several"
printf '%s refs/pull/2/head\n' "$restore" > "$T/restore.map.heads"
WS=$T/src _bop_whole_keep "$T/restore.keep" "$T/restore.map" ''
cp "$T/restore.keep/.whole" "$T/negative"
[[ $(cat "$T/negative") == "$(_bop_whole_record "$T/restore.keep" "$restore" "$base" no)" ]] || fail 'restore not negative'
for damage in legacy dropped flipped truncated; do
  case $damage in
    legacy) printf '%s %s\n' "$restore" "$base" > "$T/restore.keep/.whole" ;;
    dropped) sed 's/ no / /' "$T/negative" > "$T/restore.keep/.whole" ;;
    flipped) sed 's/ no / yes /' "$T/negative" > "$T/restore.keep/.whole" ;;
    truncated) sed 's/ oma-whole-end$//' "$T/negative" > "$T/restore.keep/.whole" ;;
  esac
  [[ $(valid restore) == ok ]] || fail "$damage negative record bypassed coverage"
done
echo 'whole proofs: changed entry, dropped negative, forged positive and truncated records fall back to coverage'

# A shallow boundary on a merged side branch hides an add/delete from git log.
# Newer main contains that addition, so losing p would let later work pass it.
git -C "$T/src" checkout -qb add "$base"
echo p > "$T/src/p"; git -C "$T/src" add .; git -C "$T/src" commit -qm add
add=$(git -C "$T/src" rev-parse HEAD)
git -C "$T/src" rm -q p; git -C "$T/src" commit -qm remove
removed=$(git -C "$T/src" rev-parse HEAD)
git -C "$T/src" checkout -qb batch "$base"
echo branch > "$T/src/branch"; git -C "$T/src" add .; git -C "$T/src" commit -qm branch
git -C "$T/src" merge -q --no-ff -m merge "$removed"
batch=$(git -C "$T/src" rev-parse HEAD)
git -C "$T/src" update-ref refs/pull/3/head "$batch"
git -C "$T/src" checkout -q map-main
git -C "$T/src" merge -q --no-ff -m newer "$add"
newer=$(git -C "$T/src" rev-parse HEAD)
git clone -q --no-local "$T/src" "$T/union"
git -C "$T/union" update-ref refs/batch/main "$main"
git -C "$T/union" update-ref refs/remotes/origin/main "$newer"
printf '%s\n' "$removed" > "$T/union/.git/shallow"
[[ $(git -C "$T/union" merge-base "$main" "$batch") == "$base" ]] || fail 'shallow merge-base fixture'
git -C "$T/union" log -m --no-renames --name-only --format= "$base..$batch" > "$T/truncated-paths"
! grep -qx p "$T/truncated-paths" || fail 'shallow log did not hide p'
printf '3 author 2026-12-01T00:00:00Z\n' > "$T/union.queue"
export WHOLE_REAL_GIT=$realgit
cat > "$T/bin/git" <<'WRAP'
#!/usr/bin/env bash
case " $* " in *' fetch '*) exit 128 ;; esac
exec "$WHOLE_REAL_GIT" "$@"
WRAP
union_map() (
  export WS=$T/union BATCH_MAP_KEEP=$T/union.keep BATCH_MAP_MAIN_TRIES=1 BATCH_MAP_RETRY_SLEEP=0 BATCH_HEADS_SHARE=0 BATCH_MAP_REST=0
  _open_map_publish() { :; }; _open_heads_publish() { :; }; _bop_main_rest_on() { return 1; }
  PATH="$T/bin:$PATH" build_open_paths "$T/union.queue" "$T/union.map"
)
union_map > /dev/null 2> "$T/union.err" || { cat "$T/union.err"; fail 'shallow map'; }
[[ $(cat "$T/union.map.missing") == 3 && ! -s $T/union.map && ! -e $T/union.keep/$batch ]] || fail 'shallow union accepted or persisted'
rm "$T/union/.git/shallow"
# Missing parent objects must fail even when there is no shallow marker.
# Clone objects are packed; use a loose-only fixture to remove this one commit.
git init -q "$T/missing"
while read -r oid type; do
  [[ $oid == "$add" ]] && continue
  git -C "$T/src" cat-file "$type" "$oid" | git -C "$T/missing" hash-object -w -t "$type" --stdin > /dev/null
done < <(git -C "$T/src" cat-file --batch-all-objects --batch-check='%(objectname) %(objecttype)')
if _bop_union_paths "$T/missing" "$base" "$batch" "$(( $(date +%s) + 60 ))" > /dev/null 2>&1; then fail 'missing parent accepted'; fi
union_map > /dev/null 2> "$T/union.err" || { cat "$T/union.err"; fail 'complete union map'; }
[[ ! -s $T/union.map.missing && -f $T/union.keep/$batch ]] && grep -q $'^p\t3\t' "$T/union.map" || fail 'complete union lost p'
# A v5 union made by the old shallow writer is not itself a proof either.
awk 'NR == 1 { $5--; print; next } $0 != "p"' "$T/union.keep/$batch" > "$T/old-union"
mv "$T/old-union" "$T/union.keep/$batch"
WS=$T/union map_main=$main main_old=$main main_tip='' out=$T/validate map_guard=1 \
  _bop_map_valid "$T/union.keep" "$T/union.map.heads" > "$T/validated"
[[ $(cat "$T/validated") == ok ]] || fail 'old under-listed v5 union reused'
echo 'union paths: shallow side-branch and missing parent fail closed; complete history retains p; old unions revalidated'

# Both map call sites reach this helper without a validation scope. Expiry at
# entry must run no Git; expiry during ancestry must prevent the next command.
cat > "$T/bin/git" <<'WRAP'
#!/usr/bin/env bash
echo "$*" >> "$WHOLE_CALLS"
case " $* " in *' rev-list --count '*) [[ ${WHOLE_EXPIRE:-0} != 1 ]] || touch "$WHOLE_EXPIRED" ;; esac
exec "$WHOLE_REAL_GIT" "$@"
WRAP
export WHOLE_CALLS=$T/ancestry.calls WHOLE_EXPIRED=$T/ancestry.expired
for bound in hdl lease validation; do
  : > "$WHOLE_CALLS"
  (
    unset _bop_validation_until hdl lease_until
    case $bound in
      hdl) hdl=$(( $(date +%s) - 1 )) ;;
      lease) hdl=$(( $(date +%s) + 600 )); lease_until() { echo 1; } ;;
      validation) hdl=$(( $(date +%s) + 600 )); _bop_validation_until=1 ;;
    esac
    if PATH="$T/bin:$PATH" WS=$T/union _bop_main_known "$main" > /dev/null; then fail "$bound expiry accepted"; fi
  )
  [[ ! -s $WHOLE_CALLS ]] || fail "$bound expiry executed Git"
done
(
  date() { if [[ -e $WHOLE_EXPIRED && $* == +%s ]]; then echo 9999999999; else command date "$@"; fi; }
  hdl=$(( $(date +%s) + 60 ))
  if WHOLE_EXPIRE=1 PATH="$T/bin:$PATH" WS=$T/union _bop_main_known "$main" > /dev/null; then fail 'mid-ancestry expiry accepted'; fi
)
[[ -f $WHOLE_EXPIRED ]] || fail 'ancestry expiry not reached'
! grep -q 'merge-base --is-ancestor' "$WHOLE_CALLS" || fail 'ancestry continued after expiry'
echo 'main ancestry: expired heads/lease/validation bounds run no Git; mid-check expiry stops subsequent ancestry'
