#!/usr/bin/env bash
# Following (supabase/migrations/048_account_follow.sql) on a scratch PostgreSQL database: every migration of the repository before
# it, 048 twice, what it may touch, then tests/follow_sql_test.sql through oma_api. Same needs as tests/test_auth_sql.sh.
# Run: bash tests/test_follow_sql.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_follow_test_$$"
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@" 2> >(grep -v 'NOTICE:' >&2 || true); }
api() { q -At -c "select pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure)"; }
# everything there is but the new names, as text
seen() { q -At -c "select 'fn', p.oid::regprocedure, p.proacl::text, md5(p.prosrc) from pg_proc p join pg_namespace s on s.oid = p.pronamespace
    where s.nspname in ('public', 'oma_private') and p.proname !~ '^(oma_follow|t_)' and p.proname <> 'oma_api' order by 2;
  select 'rel', c.oid::regclass, c.relacl::text, c.relrowsecurity from pg_class c join pg_namespace s on s.oid = c.relnamespace where s.nspname in ('public', 'oma_private') and c.relname !~ '^oma_follow' order by 2;
  select 'con', conrelid::regclass, conname, pg_get_constraintdef(oid) from pg_constraint where conrelid::regclass::text !~ 'oma_follow' order by 2, 3;"; }
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
q -c "alter default privileges in schema public grant all on tables to anon, authenticated, service_role;
  alter default privileges in schema public grant execute on functions to anon, authenticated, service_role;"
for f in supabase/migrations/0[0-2][0-9]_*.sql; do q -f "$f" >/dev/null; done
if q -f supabase/migrations/048_account_follow.sql >/dev/null 2>&1; then echo "FAIL: 048 applied without 030"; exit 1; fi
[ "$(q -At -c "select count(*) from pg_class where relname like 'oma_follow%'")" = 0 ] || { echo "FAIL: a refused 048 left something behind"; exit 1; }
for f in $(ls supabase/migrations/0[34][0-9]_*.sql | grep -v 048_); do q -f "$f" >/dev/null; done
was=$(seen); before=$(api)
q -f supabase/migrations/048_account_follow.sql
once=$(api)
q -f supabase/migrations/048_account_follow.sql
[ "$once" = "$(api)" ] || { echo "FAIL: the second time changed oma_api again"; exit 1; }
[ "$was" = "$(seen)" ] || { echo "FAIL: something that existed before is different"; diff <(echo "$was") <(seen) | head; exit 1; }
if diff <(echo "$before") <(echo "$once") | grep -q '^<'; then echo "FAIL: oma_api lost or changed a line"; exit 1; fi
n=$(q -At -c "select count(*), count(distinct m[1]) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''(follow_[a-z]+)'' then', 'g') m")
[ "$n" = "4|4" ] || { echo "FAIL: follow branches in oma_api, all and distinct: $n, not 4|4"; exit 1; }
open=$(q -At -c "select string_agg(x, ', ') from (
  select r || ' ' || p.oid::regprocedure::text as x from pg_proc p, unnest(array['anon','authenticated']) r where p.proname ~ '^oma_follow' and has_function_privilege(r, p.oid, 'execute')
  union all select r || ' ' || c.relname from pg_class c, unnest(array['anon','authenticated']) r where c.relname in ('oma_follows', 'oma_follow_visits') and (has_table_privilege(r, c.oid, 'select,insert,update,delete') or not c.relrowsecurity)) s")
[ -z "$open" ] || { echo "FAIL: reachable without the secret: $open"; exit 1; }
# the rollback, twice, gives oma_api back as it was; then 048 again
for i in 1 2; do q -f supabase/operations/048_account_follow_rollback.sql; done
[ "$before" = "$(api)" ] && [ "$was" = "$(seen)" ] || { echo "FAIL: the rollback did not give back what was there"; exit 1; }
[ "$(q -At -c "select count(*) from pg_class where relname like 'oma_follow%'")" = 0 ] || { echo "FAIL: the rollback left something behind"; exit 1; }
q -f supabase/migrations/048_account_follow.sql
[ "$once" = "$(api)" ] || { echo "FAIL: 048 after its rollback is different"; exit 1; }
out=$(psql -Xq -v ON_ERROR_STOP=1 -d "$db" -f tests/follow_sql_test.sql 2>&1) || { printf '%s\n' "$out" | grep -m1 ERROR; echo "FAIL: tests/follow_sql_test.sql"; exit 1; }
ok=$(printf '%s\n' "$out" | grep -c 'NOTICE:  ok' || true)
[ "$ok" -ge 24 ] || { echo "$out"; echo "FAIL: only $ok checks ran"; exit 1; }
# four at once for the last place: only one gets it
q -c "select t_in('r1', '77', 'Race'); insert into oma_follows select account_id, 'problem', 'x' || g, 'x' || g from oma_identities, generate_series(1, 199) g where subject = '77';" >/dev/null
for t in a b c d; do q -At -c "select t_set('r1', 'problem', 'last-$t', true)" >/dev/null & done; wait
n=$(q -At -c "select count(*) from oma_follows f join oma_identities i using (account_id) where subject = '77'")
[ "$n" = 200 ] || { echo "FAIL: $n follows after four at once, not 200"; exit 1; }
echo "follow_sql_test: $ok checks passed; 048 applied twice, nothing else changed; 200 is kept under four requests at once; the rollback gives back what was there"
