#!/usr/bin/env bash
# The database side of a person's own page (supabase/migrations/042_account_work.sql) on a scratch PostgreSQL database: every
# migration of the repository before it, 042 twice, then tests/work_sql_test.sql through oma_api.
# Same needs as tests/test_auth_sql.sh. Run: bash tests/test_work_sql.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_work_test_$$"
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@" 2> >(grep -v 'NOTICE:' >&2 || true); }
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
q -c "alter default privileges in schema public grant execute on functions to anon, authenticated, service_role;"
for f in supabase/migrations/0[0-2][0-9]_*.sql; do q -f "$f" >/dev/null; done
if q -f supabase/migrations/042_account_work.sql >/dev/null 2>&1; then echo "FAIL: 042 applied without 030"; exit 1; fi
q -f supabase/migrations/030_social_login.sql >/dev/null
if q -f supabase/migrations/042_account_work.sql >/dev/null 2>&1; then echo "FAIL: 042 applied without 038"; exit 1; fi
n=$(q -At -c "select count(*) from pg_proc where proname = 'oma_work_desk'")
[ "$n" = 0 ] || { echo "FAIL: a refused 042 left something behind"; exit 1; }
for f in supabase/migrations/03[1-9]_*.sql supabase/migrations/041_*.sql; do q -f "$f" >/dev/null; done
q -f supabase/migrations/042_account_work.sql
q -f supabase/migrations/042_account_work.sql
n=$(q -At -c "select count(*) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''work_desk'' then', 'g')")
[ "$n" = 1 ] || { echo "FAIL: oma_api has $n work_desk branches, not 1"; exit 1; }
open=$(q -At -c "select string_agg(r || ' ' || p.oid::regprocedure::text, ', ') from pg_proc p, unnest(array['anon','authenticated']) r
  where p.proname in ('oma_work_desk', 'oma_auth_identities') and has_function_privilege(r, p.oid, 'execute')")
[ -z "$open" ] || { echo "FAIL: reachable without the secret: $open"; exit 1; }
out=$(psql -Xq -v ON_ERROR_STOP=1 -d "$db" -f tests/work_sql_test.sql 2>&1) || { printf '%s\n' "$out" | tail -5; echo "FAIL: tests/work_sql_test.sql"; exit 1; }
ok=$(printf '%s\n' "$out" | grep -c 'NOTICE:  ok' || true)
[ "$ok" -ge 16 ] || { echo "$out"; echo "FAIL: only $ok checks ran"; exit 1; }
echo "work_sql_test: $ok checks passed"
