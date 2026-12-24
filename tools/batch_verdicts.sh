#!/usr/bin/env bash
# Merger side of the batch checker (batch-check.yml, tools/batch_check.sh). Called by tools/merger_loop.sh every 90 s at
# most; prints the batch verdicts not given yet as queue lines (id, head, attempt, url, updated, conclusion, title,
# mode "batch") and prepares batch/<id>/pr.txt and verdict.json for verdict(), which hands them to
# tools/verdict_one.sh exactly like a check-proof run's artifact (same diff re-check, trusted re-lint, comment, merge).
# Trusted: never runs pull request code. Artifacts are read only from runs of .github/workflows/batch-check.yml on
# main started by a schedule, a dispatch or a push: an artifact of the same name uploaded by a pull request's run
# (which runs whatever workflow the pull request brings) is never read.
# API: one call per pass, one per new artifact and one per new batch run. Full discovery runs every ten minutes.
# Needs: ROOT (the merger's directory), REPO, GH_TOKEN, FLOOR (unix time: older verdicts are not this merger's),
# START (unix time the merger started).
set -uo pipefail
# The caller allows 240s including discovery. Leave 5s for KILL and 25s for verdicts.
ref_deadline=$((SECONDS + 210))
D="$ROOT/batchv"; mkdir -p "$D/runs" "$D/art"
# Retire the previous poll's evidence before discovery can stall.
rm -f "$D/refs.txt" || exit 1
SHARDS=$(sed -n 's/^SHARDS = \([0-9][0-9]*\).*/\1/p' "$ROOT/base/tools/batch_check_yml.py" 2>/dev/null); SHARDS=${SHARDS:-8}
JQ='.artifacts[] | select(.name | test("^bv-[0-9]+$")) | select(.expired | not) | [.id, .name, .workflow_run.id] | @tsv'
if [[ -f "$ROOT/base/.github/merger-retry" ]]; then
  # The census durably replays retry receipts even when no shard is selected.
  JQ='.artifacts[] | select(.name | test("^(bv-[0-9]+|bcensus)$")) | select(.expired | not) | [.id, .name, .workflow_run.id] | @tsv'
fi
gh api "repos/$REPO/actions/artifacts?per_page=100" --jq "$JQ" > "$D/list.tsv" 2>/dev/null || : > "$D/list.tsv"
# The newest 100 repository artifacts can span only a few minutes. Reconcile all shards as well.
now=$(date -u +%s)
if [ $(( now - $(cat "$D/last_full" 2>/dev/null || echo 0) )) -ge 600 ]; then
  echo "$now" > "$D/last_full"
  if [[ -f "$ROOT/base/.github/merger-retry" ]]; then
    gh api "repos/$REPO/actions/artifacts?name=bcensus&per_page=3" --jq "$JQ" >> "$D/list.tsv"
  fi
  # Keep the full by-name reconciliation at startup and every half hour.
  # Between them a complete run inventory saves one API request per shard.
  if [ $(( now - $(cat "$D/last_by_name" 2>/dev/null || echo 0) )) -lt 1800 ] &&
      python3 -I "$ROOT/base/tools/batch_artifacts.py" "$REPO" "$SHARDS" > "$D/by_run.tsv"; then
    cat "$D/by_run.tsv" >> "$D/list.tsv"
  else
    complete=1
    for K in $(seq 0 $(( SHARDS - 1 ))); do
      gh api "repos/$REPO/actions/artifacts?name=bv-$K&per_page=3" --jq "$JQ" >> "$D/list.tsv" 2>/dev/null || complete=0
    done
    if [ "$complete" = 1 ]; then echo "$now" > "$D/last_by_name"; fi
  fi
fi
# the newest artifact of each name (ids grow); bv-<k> is overwritten by every round, so the newest holds the rest
sort -t$'\t' -k1,1nr "$D/list.tsv" | awk -F'\t' 'NF >= 3 && !seen[$2]++' > "$D/newest.tsv"
while IFS=$'\t' read -r AID NAME RID; do
  case "$AID$RID" in *[!0-9]*|'') continue ;; esac
  if [ ! -e "$D/runs/$RID" ]; then
    gh api "repos/$REPO/actions/runs/$RID" --jq 'select(.path == ".github/workflows/batch-check.yml" and .head_branch == "main" and (.event == "schedule" or .event == "workflow_dispatch" or .event == "push") and .repository.full_name == .head_repository.full_name) | .html_url' > "$D/runs/$RID.tmp" 2>/dev/null \
      && mv "$D/runs/$RID.tmp" "$D/runs/$RID"   # an empty file: not a trusted run (kept, so it is asked once)
  fi
  [ -s "$D/runs/$RID" ] || continue
  if [ ! -e "$D/art/$AID.jsonl" ]; then
    rm -f "$D/a.zip"
    gh api "repos/$REPO/actions/artifacts/$AID/zip" > "$D/a.zip" 2>/dev/null && unzip -p "$D/a.zip" verdicts.jsonl > "$D/art/$AID.tmp" 2>/dev/null \
      && mv "$D/art/$AID.tmp" "$D/art/$AID.jsonl" || continue
  fi
  printf '%s\t%s\n' "$AID" "$(cat "$D/runs/$RID")" > "$D/cur.$NAME"
done < "$D/newest.tsv"
if ! compgen -G "$D/cur.bv-*" >/dev/null && [[ ! -f "$ROOT/base/.github/merger-retry" || ! -s "$D/cur.bcensus" ]] && [[ ! -s "$ROOT/restored-queue.tsv" || ! -f "$ROOT/base/.github/merger-batch-recovery" ]]; then
  exit 0
fi
# open pull requests and their heads (git, no API): a verdict for a closed pull request or an older head is dropped
# merger_order.sh also reads refs.txt. Only publish complete reads (including
# an empty one). On failure ordinary verdicts keep their no-head fallback.
left=$((ref_deadline - SECONDS))
if (( left > 0 )) && timeout -k 5 "$left" git ls-remote "https://github.com/$REPO" 'refs/pull/*/head' 'refs/pull/*/merge' > "$D/refs.tmp" 2>/dev/null &&
    mv -f "$D/refs.tmp" "$D/refs.txt"; then
  refs="$D/refs.txt"
else
  rm -f "$D/refs.tmp"
  refs=/dev/null
fi
python3 -I - "$D" "$ROOT" "${FLOOR:-0}" "${START:-0}" "$refs" <<'PY'
import datetime, glob, json, os, re, sys, tempfile
from pathlib import Path
d, root, floor, start = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
batch = Path(root) / "batch"

def publish(path, data):
    # Readers can copy a verdict while the next cumulative shard is being read.
    # Stage outside the per-PR directory so a copy never sees a temporary file.
    try:
        if path.read_bytes() == data:
            return
    except FileNotFoundError:
        pass
    staged = tempfile.NamedTemporaryFile(dir=batch, delete=False)
    try:
        with staged:
            staged.write(data)
        os.replace(staged.name, path)
    finally:
        Path(staged.name).unlink(missing_ok=True)

head, merge = {}, {}
for line in open(sys.argv[5]):
    m = re.fullmatch(r"([0-9a-f]{40})\trefs/pull/(\d+)/(head|merge)", line.strip())
    if m:
        (head if m.group(3) == "head" else merge)[int(m.group(2))] = m.group(1)
check_refs = bool(head)
queued = set()
retry_rows = {}
if os.path.isfile(os.path.join(root, "base/.github/merger-retry")):
    sys.path.insert(0, os.path.join(root, "base/tools"))
    from merger_retry import read_rows, matching_batch_result
    try:
        retry_rows = read_rows(Path(root) / "merger-retry.jsonl")
    except (OSError, ValueError, KeyError, AssertionError) as error:
        print(f"batch: retry replay deferred ({error})", file=sys.stderr)

def sources():
    current = glob.glob(os.path.join(d, "cur.bv-*"))
    if os.path.isfile(os.path.join(root, "base/.github/merger-retry")) and os.path.isfile(os.path.join(d, "cur.bcensus")):
        current.append(os.path.join(d, "cur.bcensus"))
    for cur in sorted(current):
        aid, url = open(cur).read().strip().split("\t", 1)
        yield Path(d) / "art" / (aid + ".jsonl"), url, None
    # Historical results are restricted to the exact original row of a cold
    # checkpoint, an explicitly selected run and a positive current head listing.
    if check_refs and os.path.isfile(os.path.join(root, "base/.github/merger-batch-recovery")):
        import subprocess, zipfile
        sys.path.insert(0, os.path.join(root, "base/tools"))
        try:
            from batch_handover import historical_sources
            queued.update((Path(root) / "queue.tsv").read_text().splitlines())
            yield from historical_sources(Path(root), os.environ["REPO"], floor, head, merge)
        except (ImportError, OSError, ValueError, KeyError, TypeError, zipfile.BadZipFile, subprocess.SubprocessError) as error:
            print(f"batch: historical read deferred ({error})", file=sys.stderr)

for file, url, requested in sources():
    if not re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+/actions/runs/\d+", url):
        continue
    for line in open(file, encoding="utf-8"):
        try:
            v = json.loads(line)
            pr, h, t, verdict = int(v["pr"]), str(v["head"]), int(v["t"]), v["verdict"]
        except Exception:
            continue
        retry_payload = v.get("retry")
        replay = (bool(retry_rows) and isinstance(retry_payload, dict)
                  and matching_batch_result(retry_rows.get(retry_payload.get("parent")), v))
        if not re.fullmatch(r"[0-9a-f]{40}", h) or verdict not in ("accepted", "rejected", "fault") or (t < floor and requested is None and not replay):
            continue
        if check_refs and head.get(pr) != h:
            # A trusted round checked the second parent. Only hand off that
            # exact recheck while its merge is still advertised. A visible
            # different head always wins. The merger checks the live PR again.
            if not (requested is None and not retry_payload and pr not in head and pr in merge
                    and v.get("rechecked") is True and v.get("merge") == merge[pr]):
                continue
        if check_refs and pr not in merge and t < start:
            continue   # given before this merger started and merged or closed since (or in conflict): not again
        vid = "b%d-%s" % (pr, h[:12])
        if v.get("rechecked") is True:
            # The old run receipt exists without a disposition for the revision.
            # Keep the new trusted result immutable and distinct from that artifact.
            vid += "-r%d" % t
        marker = Path(root) / "done" / (vid + ".3")
        if marker.exists() and not replay:
            continue
        try:
            when = datetime.datetime.fromtimestamp(t, datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        except (OverflowError, OSError, ValueError):
            continue
        row = "\t".join([vid, h, "3", f"{url}#pr-{pr}-{h[:12]}", when, "success" if verdict == "accepted" else "failure",
                         f"batch #{pr}", "batch"])
        if requested is not None and row not in requested:
            continue
        w = batch / vid
        w.mkdir(parents=True, exist_ok=True)
        verdict_data = {k: v.get(k) for k in ("verdict", "reason", "problem", "kind", "polarity")}
        # The land audit (tools/land_audit.py): an accept of the checking server keeps its "checker" (and the main it was
        # checked on), so tools/verdict_one.sh holds it while .github/land-audit-stop is on main and names it in the
        # landing's message. Any other verdict.json (and order.json) is byte-identical to before. order.json carries the
        # same keys: the merger's ticket (merger_loop.sh pin_batch_verdict) is order.json less "batch", which must equal
        # verdict.json, and it is the copy tools/verdict_one.sh reads.
        audit_keys = {}
        if verdict == "accepted" and v.get("checker") == "remote":
            audit_keys["checker"] = "remote"
            if isinstance(v.get("env_commit"), str) and re.fullmatch(r"[0-9a-f]{40}", v["env_commit"]):
                audit_keys["env_commit"] = v["env_commit"]
        if os.path.isfile(os.path.join(root, "base/.github/merger-retry")) and isinstance(v.get("retry"), dict):
            audit_keys["retry"] = v["retry"]
        payload = json.dumps(dict(verdict_data, **audit_keys)).encode()
        if requested is not None and (w / "verdict.json").exists() and (w / "verdict.json").read_bytes() != payload:
            continue
        publish(w / "pr.txt", f"{pr}\n".encode())
        publish(w / "verdict.json", payload)
        # Cumulative runs can carry the same checked revision. Keep its stable
        # identity with the verdict that the worker will check against the diff.
        problem = verdict_data["problem"]
        if verdict == "accepted" and isinstance(problem, str) and re.fullmatch(r"[A-Za-z0-9_.'-]{1,255}", problem):
            record = dict(verdict_data, **audit_keys, batch=dict(id=vid, pr=pr, head=h, checked_at=when))
            publish(w / "order.json", json.dumps(record).encode())
        if requested is not None and row in queued:
            continue  # the dispatcher already holds the restored row; it only needed the files
        # A restored queue row can still need these files. Suppress a new row
        # only after hydration and only for the same receipt verdict() checks.
        if os.path.isfile(os.path.join(root, "done", f"pr.{pr}.{h}")):
            continue
        if replay and marker.exists():
            # A run marker also survives a dropped cold row; only the ledger
            # acknowledges a retry receipt. Hydrate an active review above, but
            # leave its marker/row to the worker and ordinary recovery sweep.
            if any((Path(root) / directory / marker.name).exists()
                   for directory in ("review-rows", "writer-turns")):
                continue
            # A worker may have consumed it while we were hydrating. Re-read
            # after observing no saved review before reopening a dropped row.
            try:
                latest = read_rows(Path(root) / "merger-retry.jsonl")
            except (OSError, ValueError, KeyError, AssertionError) as error:
                print(f"batch: retry replay deferred ({error})", file=sys.stderr)
                continue
            if not matching_batch_result(latest.get(retry_payload["parent"]), v):
                continue
            marker.unlink(missing_ok=True)
        print(row)
PY
