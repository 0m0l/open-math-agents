#!/usr/bin/env bash
# The migrations of accounts, 030 then 038 then 041 then 042 then 044, on an empty copy of the database: every migration of the
# repository before 030 first, one row in each of their tables, then the five in that order, twice more. Each of the two rounds
# must succeed, and nothing that was there before may differ afterwards: tables, columns, constraints, indexes, triggers,
# rights, rows and functions, except oma_api, which must keep its whole text and only gain branches.
# Needs PostgreSQL 13+ (psql, createdb). Run: bash tests/test_account_migrations.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_account_migrations_$$"
work=$(mktemp -d)
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true; rm -r "$work"' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@"; }
quiet() { q "$@" 2> >(grep -v 'NOTICE:' >&2 || true) >/dev/null; }
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
q -c "alter default privileges in schema public grant all on tables to anon, authenticated, service_role;
  alter default privileges in schema public grant execute on functions to anon, authenticated, service_role;"
before=0
for f in supabase/migrations/0[0-2][0-9]_*.sql; do quiet -f "$f"; before=$((before + 1)); done
for f in supabase/migrations/03[1-5]_*.sql; do quiet -f "$f"; before=$((before + 1)); done
# one row per table where it can be made from nothing but defaults and simple values, so that a changed row is seen too
q -c "set session_replication_role = replica;
do \$\$ declare t regclass; cols text; vals text; n int := 0; begin
  for t in select c.oid from pg_class c join pg_namespace s on s.oid = c.relnamespace where c.relkind = 'r' and s.nspname in ('public', 'oma_private') loop
    select string_agg(quote_ident(attname), ','), string_agg(case
        when format_type(atttypid, null) in ('integer', 'bigint', 'smallint', 'numeric', 'double precision', 'real') then '1'
        when format_type(atttypid, null) = 'boolean' then 'true' when format_type(atttypid, null) like 'timestamp%' then '''2026-01-01''' when format_type(atttypid, null) = 'date' then '''2026-01-01'''
        when format_type(atttypid, null) = 'uuid' then '''00000000-0000-4000-8000-000000000001''' when format_type(atttypid, null) in ('json', 'jsonb') then '''{}'''
        when format_type(atttypid, null) like '%[]' then '''{}''' else '''x''' end, ',')
      into cols, vals from pg_attribute where attrelid = t and attnum > 0 and not attisdropped and attnotnull and not atthasdef and attidentity = '';
    begin
      if cols is null then execute format('insert into %s default values', t); else execute format('insert into %s (%s) values (%s)', t, cols, vals); end if;
      n := n + 1;
    exception when others then null; end;
  end loop;
  if n < 5 then raise exception 'only % tables have a row', n; end if;
end \$\$;"
# everything about what exists now, one line each; the list of names is fixed here, before the five
q -c "create schema t_seen; create table t_seen.rel as select c.oid, c.oid::regclass::text as name from pg_class c join pg_namespace s on s.oid = c.relnamespace
    where c.relkind in ('r', 'v', 'm', 'S', 'p') and s.nspname in ('public', 'oma_private');
  create table t_seen.fn as select p.oid, p.oid::regprocedure::text as name from pg_proc p join pg_namespace s on s.oid = p.pronamespace where s.nspname in ('public', 'oma_private');"
snapshot() {
  q -At -c "
    select 'relation', r.name, c.relkind, c.relrowsecurity, c.relforcerowsecurity, c.relacl::text, c.relfilenode from t_seen.rel r left join pg_class c on c.oid = r.oid order by 2;
    select 'column', r.name, a.attname, format_type(a.atttypid, a.atttypmod), a.attnotnull, a.attacl::text, pg_get_expr(d.adbin, d.adrelid) from t_seen.rel r join pg_attribute a on a.attrelid = r.oid and a.attnum > 0
      left join pg_attrdef d on d.adrelid = a.attrelid and d.adnum = a.attnum order by 2, a.attnum;
    select 'constraint', r.name, c.conname, pg_get_constraintdef(c.oid) from t_seen.rel r join pg_constraint c on c.conrelid = r.oid order by 2, 3;
    select 'pointed at by', r.name, c.conrelid::regclass, c.conname from t_seen.rel r join pg_constraint c on c.confrelid = r.oid order by 2, 3, 4;
    select 'index', r.name, pg_get_indexdef(i.indexrelid) from t_seen.rel r join pg_index i on i.indrelid = r.oid order by 2, 3;
    select 'trigger', r.name, pg_get_triggerdef(t.oid) from t_seen.rel r join pg_trigger t on t.tgrelid = r.oid order by 2, 3;
    select 'policy', r.name, p.polname from t_seen.rel r join pg_policy p on p.polrelid = r.oid order by 2, 3;
    select 'function', f.name, p.proacl::text, p.prosecdef, md5(pg_get_functiondef(p.oid)) from t_seen.fn f left join pg_proc p on p.oid = f.oid and p.prokind in ('f', 'p') where f.name not like 'oma_api(%' order by 2;
    select 'dispatcher', f.name, p.proacl::text, p.prosecdef from t_seen.fn f join pg_proc p on p.oid = f.oid where f.name like 'oma_api(%';"
  for t in $(q -At -c "select r.name from t_seen.rel r join pg_class c on c.oid = r.oid where c.relkind = 'r' order by 1"); do
    echo "rows $t $(q -At -c "select count(*), coalesce(md5(string_agg(xmin::text || ctid::text || x::text, '|' order by ctid)), '-') from $t x")"
  done
}
api() { q -At -c "select pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure)"; }
snapshot > "$work/0"; api > "$work/api0"
tables=$(grep -c '^rows ' "$work/0"); rows=$(grep '^rows ' "$work/0" | grep -vc ' 0|-$' || true)
# a file that fails near its end leaves nothing of itself: each is one transaction
for m in 030_social_login 038_password_login 041_account_mail 042_account_work 044_held_names; do
  was=$(q -At -c "select count(*) from pg_class"; q -At -c "select count(*) from pg_proc")
  sed '$d' "supabase/migrations/$m.sql" > "$work/half.sql"; printf 'select 1/0;\ncommit;\n' >> "$work/half.sql"
  [ "$(tail -1 "supabase/migrations/$m.sql")" = "commit;" ] || { echo "FAIL: $m is not one transaction"; exit 1; }
  if q -f "$work/half.sql" >/dev/null 2>&1; then echo "FAIL: the broken copy of $m was applied"; exit 1; fi
  [ "$was" = "$(q -At -c "select count(*) from pg_class"; q -At -c "select count(*) from pg_proc")" ] || { echo "FAIL: a broken $m left something behind"; exit 1; }
  quiet -f "supabase/migrations/$m.sql" || { echo "FAIL: $m"; exit 1; }
done
for round in 1 2; do
  for m in 030_social_login 038_password_login 041_account_mail 042_account_work 044_held_names; do quiet -f "supabase/migrations/$m.sql" || { echo "FAIL: $m, round $round"; exit 1; }; done
  snapshot > "$work/$round"; api > "$work/api$round"
  diff "$work/0" "$work/$round" > "$work/diff" || { head -20 "$work/diff"; echo "FAIL: something that existed before is different after round $round"; exit 1; }
  # only lines added to the dispatcher, none removed or changed
  diff "$work/api0" "$work/api$round" > "$work/diff" || true
  if grep -q '^<' "$work/diff"; then echo "FAIL: oma_api lost or changed a line in round $round"; exit 1; fi
done
diff -q "$work/api1" "$work/api2" >/dev/null || { echo "FAIL: the second round changed oma_api again"; exit 1; }
new=$(q -At -c "select string_agg(c.relname, ' ' order by c.relname) from pg_class c join pg_namespace s on s.oid = c.relnamespace where c.relkind = 'r' and s.nspname in ('public', 'oma_private') and c.oid not in (select oid from t_seen.rel)")
[ "$new" = "oma_accounts oma_auth_sessions oma_github_names oma_identities oma_link_proofs oma_mail_addresses oma_mail_items oma_mails oma_password_resets oma_password_tries oma_passwords" ] || { echo "FAIL: new tables: $new"; exit 1; }
n=$(q -At -c "select count(*), count(distinct m[1]) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''((?:auth|mail)_[a-z_]+)'' then', 'g') m")
[ "$n" = "31|31" ] || { echo "FAIL: account branches in oma_api, all and distinct: $n, not 31|31"; exit 1; }
n=$(q -At -c "select count(*) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''work_desk'' then', 'g')")
[ "$n" = "1" ] || { echo "FAIL: $n work_desk branches in oma_api, not 1"; exit 1; }
open=$(q -At -c "select string_agg(x, ', ') from (
  select r || ' ' || p.oid::regprocedure::text as x from pg_proc p, unnest(array['anon','authenticated']) r where p.proname ~ '^oma_(auth|mail|work)_' and has_function_privilege(r, p.oid, 'execute')
  union all select r || ' ' || c.relname from pg_class c, unnest(array['anon','authenticated']) r where c.relname = any (string_to_array('$new', ' ')) and (has_table_privilege(r, c.oid, 'select,insert,update,delete') or not c.relrowsecurity)) s")
[ -z "$open" ] || { echo "FAIL: reachable without the secret: $open"; exit 1; }
# who gets a name held for nobody (044)
out=$(q -f tests/held_names_test.sql 2>&1) || { printf '%s\n' "$out" | tail -5; echo "FAIL: tests/held_names_test.sql"; exit 1; }
ok=$(printf '%s\n' "$out" | grep -c 'NOTICE:  ok' || true)
[ "$ok" -ge 20 ] || { echo "$out"; echo "FAIL: only $ok checks of held names ran"; exit 1; }
echo "held names: $ok checks passed"
echo "$before earlier migrations, $tables tables ($rows with a row): 030, 038, 041, 042, 044 applied in that order twice; nothing that existed before is different; oma_api only gained its branches; 11 new tables"
