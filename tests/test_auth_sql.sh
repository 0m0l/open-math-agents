#!/usr/bin/env bash
# The login tables and rules (supabase/migrations/030_social_login.sql) on a scratch PostgreSQL database: 002_api_gate.sql
# (the secret-gated oma_api), then 030 twice (idempotent), then tests/auth_sql_test.sql through oma_api.
# Needs psql and createdb reaching a PostgreSQL 13+ server where the current role may create databases and roles (CI:
# the runner's preinstalled PostgreSQL, started by the workflow step). Run: bash tests/test_auth_sql.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_auth_test_$$"
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@"; }
# Supabase's API roles, which the migrations grant to and revoke from (cluster-wide: created once).
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
q -f supabase/migrations/002_api_gate.sql
q -f supabase/migrations/030_social_login.sql
q -f supabase/migrations/030_social_login.sql
n=$(q -At -c "select count(*) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''auth_session'' then', 'g')")
[ "$n" = 1 ] || { echo "FAIL: oma_api has $n auth_session branches after applying 030 twice"; exit 1; }
out=$(q -f tests/auth_sql_test.sql 2>&1) || { echo "$out"; echo "FAIL: tests/auth_sql_test.sql"; exit 1; }
ok=$(printf '%s\n' "$out" | grep -c 'NOTICE:  ok' || true)
[ "$ok" -ge 40 ] || { echo "$out"; echo "FAIL: only $ok checks ran"; exit 1; }
echo "login SQL: $ok checks passed"
