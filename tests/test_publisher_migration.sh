#!/usr/bin/env bash
# Migration 035 on top of 028 (isolated Postgres from the PG* environment, an empty database): applies twice with the
# same result, back-fills a 028 row as lane 'pr', and its rollback restores 028's schema exactly (applied twice too).
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
q() { psql -XAtq -v ON_ERROR_STOP=1 "$@"; }
apply() { q -1 -f "$repo/supabase/pending-review/$1" >/dev/null 2>&1 || q -1 -f "$repo/supabase/pending-review/$1"; }
# (round 8: a refusal asserted for real: `! cmd` never stops a `set -e` script, so the earlier `! q ... rollback` lines
# asserted nothing)
refused() {
  if q -1 -f "$repo/supabase/pending-review/035_publisher_rollback.sql" >/dev/null 2>&1; then
    echo "FAIL: the 035 rollback was not refused (line ${BASH_LINENO[0]})" >&2; exit 1
  fi
}
shape() {
  q -c "select md5(string_agg(x, E'\n' order by x)) from (
          select pg_get_functiondef(p.oid) x from pg_proc p where p.pronamespace = 'merger_handoff'::regnamespace
          union all select conrelid::regclass || ' ' || conname || ' ' || pg_get_constraintdef(oid) from pg_constraint
                    where connamespace = 'merger_handoff'::regnamespace
          union all select indexdef from pg_indexes where schemaname = 'merger_handoff'
          union all select table_name || ' ' || column_name || ' ' || data_type || ' ' || is_nullable || ' ' ||
                           coalesce(column_default, '') from information_schema.columns
                    where table_schema = 'merger_handoff') s"
}
q -f "$repo/supabase/pending-review/028_merger_handoff.sql" >/dev/null
# The operator's grant block (docs/durable-publisher.md), to a probe role: 035 and its rollback keep it on offer().
q -c "do \$\$ begin if not exists (select from pg_roles where rolname = 'oma_migration_probe') then
        create role oma_migration_probe; end if; end \$\$" >/dev/null
q -c "grant usage on schema merger_handoff to oma_migration_probe;
      grant execute on all functions in schema merger_handoff to oma_migration_probe" >/dev/null
trap 'q -c "drop owned by oma_migration_probe" >/dev/null 2>&1; q -c "drop role oma_migration_probe" >/dev/null 2>&1 || :' EXIT
can() { [[ $(q -c "select has_function_privilege('oma_migration_probe', 'merger_handoff.offer($1)', 'execute')") == t ]]; }
can 'jsonb, integer'
head=$(printf '%040d' 7)
q -c "insert into merger_handoff.review (pr, head, checked_base, policy_tree, blob, path, mode, queue_row)
      values (19, '$head', '$head', '$head', '$head', 'proofs/a.lean', 'new', E'50\t$head\t1')" >/dev/null
before=$(shape)
apply 035_publisher.sql
once=$(shape)
apply 035_publisher.sql
[[ $(shape) == "$once" && $once != "$before" ]]
can 'jsonb, integer, boolean'
# Round 11: a [site] row is one receipt file and every file of a row is filed at the row's time. A store of an earlier
# 035 revision (its split holds: review.split_until, review_file.held / given_back, crossed(), split_crossed(),
# release_held(), reserves()) loses them on upgrade. Round 12: so does revision 11's settle_lane_items /
# finalize_lane_items(lane, commit, paths) (matched by commit and path only); schema_version is ('035', 12).
q -c "alter table merger_handoff.review add column split_until timestamptz;
      alter table merger_handoff.review_file add column held boolean not null default false,
                                             add column given_back boolean not null default false;
      create function merger_handoff.crossed() returns table (id bigint, path text) language sql as 'select 1::bigint, null::text';
      create function merger_handoff.release_held(text, text) returns integer language sql as 'select 0';
      create function merger_handoff.settle_lane_items(text, merger_handoff.oid, text[]) returns text language sql as 'select ''settled''';
      create function merger_handoff.finalize_lane_items(text, merger_handoff.oid, text[]) returns text language sql as 'select ''final''';
      update merger_handoff.schema_version set revision = 10" >/dev/null
apply 035_publisher.sql
[[ $(shape) == "$once" ]] || { echo "FAIL: an earlier revision's split holds survive the upgrade" >&2; exit 1; }
[[ $(q -c "select revision from merger_handoff.schema_version where migration = '035'") == 12 ]]
q -c "select merger_handoff.admission(now() + interval '1 minute')" >/dev/null
two="jsonb_build_array(jsonb_build_object('path', 'proofs/u.lean', 'blob', '$head', 'mode', 'new'),
                       jsonb_build_object('path', 'proofs/v.lean', 'blob', '$head', 'mode', 'new'))"
if q -c "select merger_handoff.offer(jsonb_build_object('lane', 'site', 'ref_key', 'c9:1', 'head', '$head',
           'checked_base', '$head', 'filing_at', '2026-12-13T10:00:00Z', 'files', $two))" >/dev/null 2>&1; then
  echo "FAIL: a two-file [site] row was taken" >&2; exit 1
fi
if q -c "select merger_handoff.offer(jsonb_build_object('lane', 'batch', 'ref_key', '9', 'head', '$head',
           'checked_base', '$head', 'filing_at', '2026-12-13T10:00:00Z',
           'files', jsonb_build_array(jsonb_build_object('path', 'proofs/u.lean', 'blob', '$head', 'mode', 'new',
                                                         'filing_at', '2026-12-13T10:05:00Z'))))" >/dev/null 2>&1; then
  echo "FAIL: a [batch] file with a filing time of its own was taken" >&2; exit 1
fi
[[ $(q -c "select merger_handoff.offer_site('c9', '$head', jsonb_build_array(jsonb_build_object('lane', 'site',
           'ref_key', 'c9:1', 'head', '$head', 'checked_base', '$head', 'filing_at', '2026-12-13T10:00:00Z',
           'landing', jsonb_build_object('claim', 'c9'),
           'files', jsonb_build_array(jsonb_build_object('path', 'proofs/u.lean', 'blob', '$head', 'mode', 'new')))))") == acknowledged ]]
[[ $(q -c "select merger_handoff.outcome('site', 'c9', '$head')") == pending ]]
q -c "delete from merger_handoff.review where ref_key like 'c9:%'" >/dev/null
q -c "select merger_handoff.admission(null)" >/dev/null
# A 028 row has no createdAt: its filing time is a stand-in that never meets a real one on a path (below).
[[ $(q -c "select filing_known from merger_handoff.review") == f ]]
# With the switch off (no sole publisher admission yet) every limit is still 028's.
limits() { q -c "select (l).pending || ' ' || (l).stage_members || ' ' || (l).credit_stop || ' ' || (l).credit_claim_batch
                 || ' ' || (l).cooldown_seconds || ' ' || (l).admit_window_seconds || ' ' || (l).in_use
                 from (select merger_handoff.effective_limits() l) s"; }
window() { q -c "select extract(epoch from admit_until - now())::int from merger_handoff.publisher"; }
[[ $(limits) == '512 64 256 32 90 75 false' ]]
q -c "select merger_handoff.admission(now() + interval '1 hour')" >/dev/null
(( $(window) <= 75 ))
if q -c "select merger_handoff.offer(jsonb_build_object('pr', 20, 'head', '$head', 'checked_base', '$head',
        'policy_tree', '$head', 'blob', '$head', 'path', 'proofs/x.lean', 'mode', 'new', 'queue_row', E'51\t$head\t1'), 513)" \
  >/dev/null 2>&1; then echo "FAIL: a pending limit over 028's 512 was taken" >&2; exit 1; fi
# The sole publisher's admission switches its limits on; any other admission call (close, drain, the dedicated
# writer) switches them off again.
q -c "select merger_handoff.admission(now() + interval '1 hour', true)" >/dev/null
[[ $(limits) == '20000 500 5000 500 90 900 true' ]] && (( $(window) > 800 ))
q -c "select merger_handoff.admission(now() + interval '1 hour')" >/dev/null
[[ $(limits) == '512 64 256 32 90 75 false' ]] && (( $(window) <= 75 ))
q -c "select merger_handoff.admission(now() + interval '1 hour', true)" >/dev/null
q -c "select merger_handoff.admission(null, true)" >/dev/null
[[ $(limits) == '512 64 256 32 90 75 false' ]]
[[ $(q -c "select lane || ' ' || ref_key || ' ' || extract(epoch from filing_at)::int || ' ' || parents[1]
           || ' ' || (files->0->>'path') from merger_handoff.review") == "pr 19 19 $head proofs/a.lean" ]]
[[ $(q -c "select path from merger_handoff.review_file") == proofs/a.lean ]]
[[ $(q -c "select pending || ' ' || stage_members || ' ' || credit_stop || ' ' || credit_claim_batch
           from merger_handoff.publisher_limits") == '20000 500 5000 500' ]]
# C1e, 036 (data only, on 035 revision >= 12): stage members 500 -> 1500, credit stop 5000 -> 25000 where still at 035's
# defaults; no shape change; with the switch off every limit in force is still 028's. Applied twice, rolled back twice.
row() { q -c "select pending || ' ' || stage_members || ' ' || credit_stop || ' ' || credit_claim_batch
              from merger_handoff.publisher_limits"; }
shape035=$(shape)
apply 036_publisher_widen.sql
apply 036_publisher_widen.sql
[[ $(row) == '20000 1500 25000 500' && $(shape) == "$shape035" ]] || { echo "FAIL: 036 limits or shape" >&2; exit 1; }
[[ $(q -c "select revision from merger_handoff.schema_version where migration = '036'") == 1 ]]
[[ $(q -c "select revision from merger_handoff.schema_version where migration = '035'") == 12 ]]
[[ $(limits) == '512 64 256 32 90 75 false' ]] || { echo "FAIL: 036 changed a limit in force while off" >&2; exit 1; }
q -c "select merger_handoff.admission(now() + interval '1 hour', true)" >/dev/null
[[ $(limits) == '20000 1500 25000 500 90 900 true' ]]
q -c "select merger_handoff.admission(null)" >/dev/null
q -1 -f "$repo/supabase/pending-review/036_publisher_widen_rollback.sql" >/dev/null
q -1 -f "$repo/supabase/pending-review/036_publisher_widen_rollback.sql" >/dev/null
[[ $(row) == '20000 500 5000 500' && $(shape) == "$shape035" ]] || { echo "FAIL: 036 rollback" >&2; exit 1; }
[[ $(q -c "select count(*) from merger_handoff.schema_version where migration = '036'") == 0 ]]
# A value set by hand is kept by 036 and by its rollback.
q -c "update merger_handoff.publisher_limits set stage_members = 700" >/dev/null
apply 036_publisher_widen.sql
[[ $(row) == '20000 700 25000 500' ]] || { echo "FAIL: 036 overwrote a hand-set value" >&2; exit 1; }
q -1 -f "$repo/supabase/pending-review/036_publisher_widen_rollback.sql" >/dev/null
[[ $(row) == '20000 700 5000 500' ]]
q -c "update merger_handoff.publisher_limits set stage_members = 500" >/dev/null
# 036 refuses without 035 revision 12.
q -c "update merger_handoff.schema_version set revision = 11 where migration = '035'" >/dev/null
if q -1 -f "$repo/supabase/pending-review/036_publisher_widen.sql" >/dev/null 2>&1; then
  echo "FAIL: 036 ran on 035 revision 11" >&2; exit 1
fi
q -c "update merger_handoff.schema_version set revision = 12 where migration = '035'" >/dev/null
[[ $(row) == '20000 500 5000 500' ]]
# 038 (on 035 revision >= 12): return_to_review(items, why default null) replaces return_to_review(items) in one
# transaction (no second overload), keeps its EXECUTE grants, never grants PUBLIC, records ('038', 1); its rollback
# puts 028's function back exactly, with the same grants.
fn() { q -c "select string_agg(p.oid::regprocedure::text, ',') from pg_proc p
             where p.pronamespace = 'merger_handoff'::regnamespace and p.proname = 'return_to_review'"; }
may() { [[ $(q -c "select has_function_privilege('$1', 'merger_handoff.return_to_review($2)', 'execute')") == "$3" ]]; }
shape038=$(shape)
[[ $(fn) == 'merger_handoff.return_to_review(bigint[])' ]] || { echo "FAIL: before 038: $(fn)" >&2; exit 1; }
may oma_migration_probe 'bigint[]' t || { echo "FAIL: before 038: no EXECUTE grant" >&2; exit 1; }
may public 'bigint[]' f || { echo "FAIL: before 038: PUBLIC" >&2; exit 1; }
apply 038_return_reason.sql
once038=$(shape)
apply 038_return_reason.sql
[[ $(shape) == "$once038" && $once038 != "$shape038" ]] || { echo "FAIL: 038 not idempotent" >&2; exit 1; }
[[ $(fn) == 'merger_handoff.return_to_review(bigint[],text)' ]] || { echo "FAIL: 038 left $(fn)" >&2; exit 1; }
may oma_migration_probe 'bigint[], text' t || { echo "FAIL: 038 lost the EXECUTE grant" >&2; exit 1; }
may public 'bigint[], text' f || { echo "FAIL: 038 granted PUBLIC" >&2; exit 1; }
[[ $(q -c "select revision from merger_handoff.schema_version where migration = '038'") == 1 ]] || { echo "FAIL: 038 row" >&2; exit 1; }
q -1 -f "$repo/supabase/pending-review/038_return_reason_rollback.sql" >/dev/null
q -1 -f "$repo/supabase/pending-review/038_return_reason_rollback.sql" >/dev/null
[[ $(shape) == "$shape038" ]] || { echo "FAIL: 038 rollback" >&2; exit 1; }
may oma_migration_probe 'bigint[]' t || { echo "FAIL: 038 rollback lost the EXECUTE grant" >&2; exit 1; }
may public 'bigint[]' f || { echo "FAIL: 038 rollback granted PUBLIC" >&2; exit 1; }
[[ $(q -c "select count(*) from merger_handoff.schema_version where migration = '038'") == 0 ]] || { echo "FAIL: 038 row kept" >&2; exit 1; }
q -c "update merger_handoff.schema_version set revision = 11 where migration = '035'" >/dev/null
if q -1 -f "$repo/supabase/pending-review/038_return_reason.sql" >/dev/null 2>&1; then
  echo "FAIL: 038 ran on 035 revision 11" >&2; exit 1
fi
q -c "update merger_handoff.schema_version set revision = 12 where migration = '035'" >/dev/null
# Batch and site rows must be decided, settled and 72 h old before a rollback; shadow rows are simply dropped.
q -c "select merger_handoff.offer(jsonb_build_object('lane', 'site', 'ref_key', 'c1:1', 'head', '$head',
        'checked_base', '$head', 'filing_at', '2026-12-13T10:00:00Z',
        'files', jsonb_build_array(jsonb_build_object('path', 'proofs/s.lean', 'blob', '$head', 'mode', 'new'))),
        null, true)" >/dev/null
q -c "select merger_handoff.admission(now() + interval '1 minute')" >/dev/null
# A lane row never waits behind (or passes) the 028 row's stand-in filing time on its path: closed until it is decided.
[[ $(q -c "select merger_handoff.offer(jsonb_build_object('lane', 'batch', 'ref_key', '6', 'head', '$head',
        'checked_base', '$head', 'filing_at', '2026-12-13T10:00:00Z',
        'files', jsonb_build_array(jsonb_build_object('path', 'proofs/a.lean', 'blob', '$head', 'mode', 'new'))))") == closed ]]
q -c "select merger_handoff.offer(jsonb_build_object('lane', 'batch', 'ref_key', '5', 'head', '$head',
        'checked_base', '$head', 'filing_at', '2026-12-13T10:00:00Z',
        'files', jsonb_build_array(jsonb_build_object('path', 'proofs/b.lean', 'blob', '$head', 'mode', 'new'))))" >/dev/null
refused
# Decided less than 72 h ago: the lanes' wait (outcome()) still reads it, so the rollback refuses.
q -c "update merger_handoff.review set disposition = 'merged' where lane = 'batch'" >/dev/null
[[ $(q -c "select decided_at > now() - interval '1 minute' from merger_handoff.review where lane = 'batch'") == t ]]
refused
q -c "update merger_handoff.review set decided_at = now() - interval '73 hours' where lane = 'batch'" >/dev/null
# A staged attempt refuses it too.
other=$(printf '%040d' 8)
q -c "insert into merger_handoff.attempt (main_before, main_after, journal_after, owner_before, owner_after, members)
      values ('$head', '$other', '$other', '$head', '$other', '[]')" >/dev/null
refused
q -c "delete from merger_handoff.attempt" >/dev/null
# Round 8: every lane credit settled here AND final at the site (D1). A [site] credit settled but whose receipts' credit
# states the site has not taken yet: refused (after a rollback every sweep would postpone them: a 028 store names no
# landing); finalize_lane_items records it, then the rollback goes on. A [batch] settle is final at once (that lane
# settles only files the site has credited).
q -c "select merger_handoff.offer(jsonb_build_object('lane', 'site', 'ref_key', 'c2:1', 'head', '$head',
        'checked_base', '$head', 'filing_at', '2026-12-13T10:00:00Z',
        'files', jsonb_build_array(jsonb_build_object('path', 'proofs/c.lean', 'blob', '$head', 'mode', 'new'))))" >/dev/null
smerge=$(printf '%040d' 21); bmerge=$(printf '%040d' 22)
q -c "update merger_handoff.review set disposition = 'merged' where lane = 'site' and ref_key = 'c2:1'" >/dev/null
q -c "update merger_handoff.review set decided_at = now() - interval '73 hours' where lane in ('batch', 'site')" >/dev/null
q -c "insert into merger_handoff.credit (review_id, merge) select id, '$smerge' from merger_handoff.review where ref_key = 'c2:1';
      insert into merger_handoff.credit (review_id, merge) select id, '$bmerge' from merger_handoff.review where lane = 'batch' and ref_key = '5'" >/dev/null
# (round 12: by the row's key too, the [site] receipt number, the [batch] pull request)
[[ $(q -c "select merger_handoff.settle_lane_items('site', '2', '$smerge', array['proofs/c.lean'])") == none ]]
[[ $(q -c "select merger_handoff.settle_lane_items('site', '1', '$smerge', array['proofs/c.lean'])") == settled ]]
[[ $(q -c "select merger_handoff.settle_lane_items('batch', '5', '$bmerge', array['proofs/b.lean'])") == settled ]]
refused
[[ $(q -c "select merger_handoff.finalize_lane_items('site', '1', '$bmerge', array['proofs/c.lean'])") == none ]]
[[ $(q -c "select merger_handoff.finalize_lane_items('site', '3', '$smerge', array['proofs/c.lean'])") == none ]]
refused
[[ $(q -c "select merger_handoff.finalize_lane_items('site', '1', '$smerge', array['proofs/c.lean'])") == final ]]
# Older than 72 h, settled and final: the rollback deletes the batch and site rows themselves.
apply 035_publisher_rollback.sql
apply 035_publisher_rollback.sql
[[ $(shape) == "$before" ]]
can 'jsonb, integer'
# On 028 alone: 036 refuses, and its rollback has nothing to do.
if q -1 -f "$repo/supabase/pending-review/036_publisher_widen.sql" >/dev/null 2>&1; then
  echo "FAIL: 036 ran without 035" >&2; exit 1
fi
q -1 -f "$repo/supabase/pending-review/036_publisher_widen_rollback.sql" >/dev/null
[[ $(shape) == "$before" ]]
# On 028 alone 038 refuses too.
if q -1 -f "$repo/supabase/pending-review/038_return_reason.sql" >/dev/null 2>&1; then
  echo "FAIL: 038 ran without 035" >&2; exit 1
fi
[[ $(q -c "select count(*) || ' ' || min(pr) from merger_handoff.review") == '1 19' ]]
apply 035_publisher.sql
[[ $(shape) == "$once" ]]
can 'jsonb, integer, boolean'
echo 'Migration 035 is idempotent, back-fills 028 rows, keeps 028 limits until use, keeps grants, and its rollback restores 028 exactly; 036 widens only the limits row and rolls back; 038 swaps the return_to_review signature, keeps its grants and rolls back exactly.'
