#!/usr/bin/env bash
# supabase/pending-review/041_credit_awards.sql (the award log) on a PostgreSQL 16 built from supabase/migrations 001,
# 004 and 035 (isolated database from the PG* environment, created and dropped here): applied twice (the same state,
# the backfill once); every award call is logged once per (source, problem, link), the second registration of a
# reduction that oma_reductions skips (on conflict (id) do nothing) included; an award later set to 'rejected' stays in
# the log; a '#closed' parent credit is source 'closed'; the log refuses update, delete and truncate; the rollback
# (twice) drops the log and keeps every award. End to end with tools/credit_check.py: a reduction credited by a receipt
# AND a pull request is bad from the log, and the same store read from the award tables (one row) is never clean.
# Run: PGHOST=... PGPORT=... PGUSER=... bash tests/test_credit_awards_migration.sh
set -euo pipefail
export PGOPTIONS="${PGOPTIONS:-} -c client_min_messages=warning"
repo=$(cd "$(dirname "$0")/.." && pwd)
db=credit_awards_test_$$
fail() { echo "FAIL: $* (line ${BASH_LINENO[0]})" >&2; exit 1; }
tmp=$(mktemp -d)
cleanup() { dropdb --if-exists "$db" >/dev/null 2>&1 || true; rm -rf "$tmp"; }
trap cleanup EXIT
createdb "$db"
q() { psql -XAtq -v ON_ERROR_STOP=1 -d "$db" "$@"; }
# (Supabase's roles, which the migrations grant to and revoke from: created when missing, as on Supabase)
psql -XAtq -v ON_ERROR_STOP=1 -d "$db" -c "do \$\$ begin
  if not exists (select 1 from pg_roles where rolname = 'anon') then create role anon nologin; end if;
  if not exists (select 1 from pg_roles where rolname = 'authenticated') then create role authenticated nologin; end if;
  if not exists (select 1 from pg_roles where rolname = 'service_role') then create role service_role nologin; end if;
end \$\$" >/dev/null
for m in 001_init.sql 004_pnp_parity.sql 035_events_once.sql; do q -1 -f "$repo/supabase/migrations/$m" >/dev/null; done
SITE=https://lefttosolve.com REPO=https://github.com/example/open-math-agents

# awards recorded before the log: a first solve and a reduction (backfilled)
q -c "insert into oma_solutions (problem_id, handle, pr_url, verdict) values ('old', 'h1', '$REPO/pull/1', 'accepted');
      insert into oma_solutions (problem_id, handle, pr_url, verdict) values ('gone', 'h1', '$REPO/pull/2', 'rejected');
      select oma_register_reduction('old.R1', 'old', 'h1', '$REPO/pull/3', 'M', '[\"a\", \"b\"]'::json, 2);" >/dev/null
q -1 -f "$repo/supabase/pending-review/041_credit_awards.sql" >/dev/null
q -1 -f "$repo/supabase/pending-review/041_credit_awards.sql" >/dev/null
[[ $(q -c "select string_agg(source || ':' || problem_id || ':' || backfilled, ' ' order by source, problem_id) from oma_credit_awards") \
   == "reduction:old.R1:true solution:old:true" ]] || fail "backfill: $(q -c 'table oma_credit_awards')"
echo "ok: 041 applies twice; the awards already recorded are backfilled once (a rejected row is not an award)"

# a reduction registered by its receipt, then by a pull request: one oma_reductions row, two award events
q -c "select oma_register_reduction('Q.R1', 'Q', 'h2', '$SITE/r/1#reductions/Q.R1.lean', 'M', '[\"a\", \"b\"]'::json, 2);
      select oma_register_reduction('Q.R1', 'Q', 'h3', '$REPO/pull/31#reductions/Q.R1.lean', 'M', '[\"a\", \"b\"]'::json, 2);
      select oma_register_reduction('Q.R1', 'Q', 'h2', '$SITE/r/1#reductions/Q.R1.lean', 'M', '[\"a\", \"b\"]'::json, 2);" >/dev/null
[[ $(q -c "select count(*) from oma_reductions where id = 'Q.R1'") == 1 ]] || fail "oma_reductions should keep one row"
[[ $(q -c "select string_agg(kept::text, ',' order by id) from oma_credit_awards where problem_id = 'Q.R1'") == "true,false" ]] \
  || fail "reduction events: $(q -c "select * from oma_credit_awards where problem_id = 'Q.R1'")"
echo "ok: a reduction registered by a receipt and by a pull request: one table row, two award events (the second kept = false); a replay adds none"

# a first solve, sent again, then withdrawn (verdict 'rejected'): one award event, never removed
q -c "select oma_verdict2('P', 'h4', '$SITE/r/2#proofs/P.lean', 'accepted', 'proof', 'a', 'm', 5);
      select oma_verdict2('P', 'h4', '$SITE/r/2#proofs/P.lean', 'accepted', 'proof', 'a', 'm', 5);
      select oma_verdict2('P', 'h4', '$SITE/r/2#proofs/P.lean', 'rejected', 'proof', 'a', 'm', 5);" >/dev/null
[[ $(q -c "select verdict from oma_solutions where problem_id = 'P'") == rejected ]] || fail "oma_solutions should read rejected"
[[ $(q -c "select count(*) from oma_credit_awards where source = 'solution' and problem_id = 'P'") == 1 ]] || fail "P's award event"
echo "ok: a first solve sent twice is one award event, and it stays in the log after the row is set to rejected"

# a reduction's closing credit of its parent (pr_url || '#closed'), a statement logged twice, a shorter proof
q -c "insert into oma_solutions (problem_id, handle, pr_url, verdict) values ('Q', 'h2', '$SITE/r/1#reductions/Q.R1.lean#closed', 'accepted');
      select oma_log('formalized', 'S', 'h5', '$SITE/r/3#statements/S.lean');
      select oma_log('formalized', 'S', 'h5', '$SITE/r/3#statements/S.lean');" >/dev/null
[[ $(q -c "select source from oma_credit_awards where link like '%#closed'") == closed ]] || fail "closed source"
[[ $(q -c "select count(*) from oma_credit_awards where source = 'formalized' and problem_id = 'S'") == 1 ]] || fail "formalized once"
echo "ok: a '#closed' parent credit is source 'closed'; a statement logged twice is one event"

for op in "update oma_credit_awards set link = 'x'" "delete from oma_credit_awards" "truncate oma_credit_awards"; do
  if q -c "$op" >/dev/null 2>&1; then fail "the log allowed: $op"; fi
done
echo "ok: the log refuses update, delete and truncate"

# end to end: tools/credit_check.py against this store (receipt 1 landed the reduction, a pull request too)
cat > "$tmp/d1.json" <<EOF
[{"seq": 1, "path": "reductions/Q.R1.lean", "would_credit": 1, "accepted_at": "2026-12-19T16:00:00.000Z",
  "credit_at": "2026-12-19T16:00:00.000Z", "state": "accepted", "credit": "ok"}]
EOF
python3 -I "$repo/tools/credit_check.py" awards-sql --since 2026-12-19T14:43:00.000Z --d1-json "$tmp/d1.json" > "$tmp/log.sql"
python3 -I "$repo/tools/credit_check.py" awards-sql --from tables --since 2026-12-19T14:43:00.000Z --d1-json "$tmp/d1.json" > "$tmp/tables.sql"
psql -Xq -1 --csv -v ON_ERROR_STOP=1 -d "$db" -f "$tmp/log.sql" > "$tmp/log.csv"
psql -Xq -1 --csv -v ON_ERROR_STOP=1 -d "$db" -f "$tmp/tables.sql" > "$tmp/tables.csv"
rc=0; python3 -I "$repo/tools/credit_check.py" check --since 2026-12-19T14:43:00.000Z --mode live --d1-json "$tmp/d1.json" \
  --awards "$tmp/log.csv" > "$tmp/out" 2>&1 || rc=$?
[[ $rc == 1 ]] && grep -q $'^path\treductions/Q.R1.lean\t\t1\t2\tbad' "$tmp/out" || fail "credit_check from the log: rc $rc $(cat "$tmp/out")"
rc=0; python3 -I "$repo/tools/credit_check.py" check --since 2026-12-19T14:43:00.000Z --mode live --d1-json "$tmp/d1.json" \
  --awards "$tmp/tables.csv" > "$tmp/out" 2>&1 || rc=$?
[[ $rc != 0 ]] || fail "credit_check from the tables (the double hidden) passed: $(cat "$tmp/out")"
echo "ok: credit_check: the reduction's double is bad from the log; from the award tables (one row) it is not clean (exit $rc)"

n_sol=$(q -c "select count(*) from oma_solutions") n_red=$(q -c "select count(*) from oma_reductions") n_ev=$(q -c "select count(*) from oma_events")
q -1 -f "$repo/supabase/pending-review/041_credit_awards_rollback.sql" >/dev/null
q -1 -f "$repo/supabase/pending-review/041_credit_awards_rollback.sql" >/dev/null
[[ $(q -c "select to_regclass('public.oma_credit_awards') is null") == t ]] || fail "rollback left the log"
[[ "$(q -c "select count(*) from oma_solutions") $(q -c "select count(*) from oma_reductions") $(q -c "select count(*) from oma_events")" \
   == "$n_sol $n_red $n_ev" ]] || fail "rollback changed an award table"
q -c "select oma_verdict2('P2', 'h4', '$REPO/pull/9', 'accepted', 'proof', 'a', 'm', 1)" >/dev/null
echo "ok: the rollback (twice) drops the log and its triggers, keeps every award, and credits still work"
echo "credit awards migration: all cases passed"
