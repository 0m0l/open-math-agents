#!/usr/bin/env bash
# The rules of the site's emails (supabase/migrations/041_account_mail.sql, 046_mail_pull_requests.sql) on a scratch PostgreSQL database: 001 to 029, 030
# and 038 first, 041 twice (idempotent), then tests/mail-sql.mjs: lib/mailcore.ts with a fake sender against that database.
# Needs what tests/test_auth_sql.sh needs, and Node 22.6+. Run: bash tests/test_mail_sql.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_mail_test_$$"
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@"; }
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
for f in supabase/migrations/0[0-2][0-9]_*.sql; do q -f "$f" 2> >(grep -v 'NOTICE:' >&2 || true) >/dev/null; done
if q -f supabase/migrations/030_social_login.sql -f supabase/migrations/041_account_mail.sql >/dev/null 2>&1; then echo "FAIL: 041 applied without 038"; exit 1; fi
for m in 038_password_login 041_account_mail 041_account_mail 046_mail_pull_requests 046_mail_pull_requests; do q -f "supabase/migrations/$m.sql" 2> >(grep -v 'NOTICE:.*already exists' >&2 || true); done
n=$(q -At -c "select count(*) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''(mail_[a-z]+|auth_session)'' then', 'g')")
[ "$n" = 14 ] || { echo "FAIL: oma_api has $n mail and session branches after applying 041 and 046 twice, not 14"; exit 1; }
MAIL_TEST_DB="$db" node --experimental-strip-types --no-warnings --test --test-concurrency=1 tests/mail-sql.mjs
