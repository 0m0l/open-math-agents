#!/usr/bin/env bash
# The database side of the language choice (supabase/migrations/049_account_lang.sql) on a scratch PostgreSQL database: the
# migrations before it, 049 twice, then tests/lang_sql_test.sql through oma_api. Same needs as tests/test_auth_sql.sh.
# Run: bash tests/test_lang_sql.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_lang_test_$$"
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@" 2> >(grep -v 'NOTICE:' >&2 || true); }
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
q -c "alter default privileges in schema public grant execute on functions to anon, authenticated, service_role;"
for f in supabase/migrations/0[0-2][0-9]_*.sql; do q -f "$f" >/dev/null; done
if q -f supabase/migrations/049_account_lang.sql >/dev/null 2>&1; then echo "FAIL: 049 applied without 030"; exit 1; fi
for f in supabase/migrations/03[0-9]_*.sql supabase/migrations/04[0-8]_*.sql; do q -f "$f" >/dev/null; done
before=$(q -At -c "select count(*) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''[a-z_]+'' then', 'g')")
q -f supabase/migrations/049_account_lang.sql
q -f supabase/migrations/049_account_lang.sql
after=$(q -At -c "select count(*) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''[a-z_]+'' then', 'g')")
[ "$after" = $((before + 2)) ] || { echo "FAIL: oma_api went from $before to $after branches"; exit 1; }
open=$(q -At -c "select string_agg(r || ' ' || p.oid::regprocedure::text, ', ') from pg_proc p, unnest(array['anon','authenticated']) r
  where p.proname in ('oma_lang_get', 'oma_lang_set') and has_function_privilege(r, p.oid, 'execute')")
[ -z "$open" ] || { echo "FAIL: reachable without the secret: $open"; exit 1; }
open=$(q -At -c "select r from unnest(array['anon','authenticated']) r where has_table_privilege(r, 'public.oma_account_langs', 'select, insert, update, delete')")
[ -z "$open" ] || { echo "FAIL: the table is open to $open"; exit 1; }
out=$(psql -Xq -v ON_ERROR_STOP=1 -d "$db" -f tests/lang_sql_test.sql 2>&1) || { printf '%s\n' "$out" | tail -5; echo "FAIL: tests/lang_sql_test.sql"; exit 1; }
ok=$(printf '%s\n' "$out" | grep -c 'NOTICE:  ok' || true)
[ "$ok" -ge 11 ] || { echo "$out"; echo "FAIL: only $ok checks ran"; exit 1; }
for _ in 1 2; do q -f supabase/pending-review/049_account_lang_rollback.sql; done
after=$(q -At -c "select count(*) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''[a-z_]+'' then', 'g')")
left=$(q -At -c "select count(*) from pg_proc where proname like 'oma_lang_%'")$(q -At -c "select coalesce(to_regclass('public.oma_account_langs')::text, '')")
[ "$after" = "$before" ] && [ "$left" = 0 ] || { echo "FAIL: the rollback left $after branches (before: $before), $left"; exit 1; }
echo "lang_sql_test: $ok checks passed, and the rollback puts everything back"
