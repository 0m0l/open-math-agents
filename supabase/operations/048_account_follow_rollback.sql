-- Rollback of 048_account_follow.sql: takes its four branches out of oma_api, then drops its functions and its two tables. The lists of
-- what accounts follow are lost. Turning ACCOUNT_FOLLOW off is enough in most cases and loses nothing. Idempotent. Not applied.
begin;
set local lock_timeout = '3s';
do $u$ declare d text := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure); d2 text; begin
  d2 := replace(d, $y$    when 'follow_state' then
      return oma_follow_state(a->>'session', a->>'kind', a->>'target');
    when 'follow_set' then
      return oma_follow_set(a->>'session', a->>'kind', a->>'shown', (a->>'on')::boolean);
    when 'follow_list' then
      return oma_follow_list(a->>'session');
    when 'follow_visit' then
      return oma_follow_visit(a->>'session');
$y$, '');
  if d2 = d and position('follow_' in d) > 0 then raise exception 'follow branches not found as written'; end if;
  execute d2;
end $u$;
drop function if exists oma_follow_visit(text), oma_follow_list(text), oma_follow_set(text,text,text,boolean), oma_follow_state(text,text,text), oma_follow_account(text);
drop table if exists oma_follows, oma_follow_visits;
commit;
