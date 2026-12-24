-- Rollback of 049_account_lang.sql. Idempotent; not a migration, never applied by itself. The choices people made are deleted.
-- Set NEXT_PUBLIC_LANGS to "0" and deploy first (.github/workflows/deploy-cloudflare.yml).
begin;
set local lock_timeout = '3s';
do $u$ declare d text; d2 text; begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  d2 := replace(d, $x$    when 'lang_get' then
      return oma_lang_get(a->>'session');
    when 'lang_set' then
      return oma_lang_set(a->>'session', a->>'lang');
$x$, '');
  if d2 = d and position('lang_get' in d) > 0 then raise exception 'branch not found'; end if;
  if d2 <> d then execute d2; end if;
end $u$;
drop function if exists oma_lang_get(text); drop function if exists oma_lang_set(text, text); drop table if exists oma_account_langs;
commit;
