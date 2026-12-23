#!/usr/bin/env bash
# The identifier and password tables and rules (supabase/migrations/038_password_login.sql) on a scratch PostgreSQL
# database: 002, 030, then 038 twice (idempotent), then the rules of 030 again (nothing of them changed) and
# tests/password_sql_test.sql, all through oma_api. Same needs as tests/test_auth_sql.sh. Run: bash tests/test_password_sql.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_password_test_$$"
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@"; }
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
# Supabase gives new tables and functions of schema public to these roles by default: the migration must take it back.
q -c "alter default privileges in schema public grant all on tables to anon, authenticated, service_role;
  alter default privileges in schema public grant execute on functions to anon, authenticated, service_role;"
q -f supabase/migrations/002_api_gate.sql
if q -f supabase/migrations/038_password_login.sql >/dev/null 2>&1; then echo "FAIL: 038 applied without 030"; exit 1; fi
q -f supabase/migrations/030_social_login.sql
q -f supabase/migrations/038_password_login.sql
q -f supabase/migrations/038_password_login.sql
q -f supabase/migrations/030_social_login.sql
n=$(q -At -c "select count(*) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''auth_(pw_begin|session|link_remove)'' then', 'g')")
[ "$n" = 3 ] || { echo "FAIL: oma_api has $n of the 3 branches looked for"; exit 1; }
open=$(q -At -c "select string_agg(x, ', ') from (
  select r || ' ' || p.oid::regprocedure::text as x from pg_proc p, unnest(array['anon','authenticated']) r
    where p.proname like 'oma_auth%' and has_function_privilege(r, p.oid, 'execute')
  union all select r || ' ' || c.relname from pg_class c, unnest(array['anon','authenticated']) r
    where c.relkind = 'r' and c.relname ~ '^oma_(password|account|identit|auth|link|github)' and (has_table_privilege(r, c.oid, 'select,insert,update,delete') or not c.relrowsecurity)) s")
[ -z "$open" ] || { echo "FAIL: reachable without the secret: $open"; exit 1; }
for t in auth_sql_test password_sql_test; do
  out=$(q -f "tests/$t.sql" 2>&1) || { echo "$out" | tail -5; echo "FAIL: tests/$t.sql"; exit 1; }
  ok=$(printf '%s\n' "$out" | grep -c 'NOTICE:  ok' || true)
  [ "$ok" -ge 40 ] || { echo "$out"; echo "FAIL: only $ok checks ran in $t"; exit 1; }
  echo "$t: $ok checks passed"
  q -c "truncate oma_accounts cascade" 
done
