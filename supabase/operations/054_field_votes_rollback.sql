-- Rollback of 054_field_votes.sql: takes its three branches out of oma_api, then drops its functions and its three tables. All votes are
-- lost. Turning NEXT_PUBLIC_VOTE off is enough in most cases and loses nothing. Idempotent. Not applied.
begin;
set local lock_timeout = '3s';
do $u$ declare d text := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure); d2 text; begin
  d2 := replace(d, $y$    when 'vote_mine' then
      return oma_vote_mine(a->>'session', a->'known');
    when 'vote_set' then
      return oma_vote_set(a->>'session', a->>'field', (a->>'on')::boolean, a->'known', a->>'place');
    when 'vote_totals' then
      return oma_vote_totals(a->'known');
$y$, '');
  if d2 = d and position('oma_vote_' in d) > 0 then raise exception 'vote branches not found as written'; end if;
  execute d2;
end $u$;
drop function if exists oma_vote_totals(json), oma_vote_set(text,text,boolean,json,text), oma_vote_mine(text,json), oma_vote_state(uuid,text[]), oma_vote_account(text), oma_vote_known(json);
drop table if exists oma_field_votes, oma_vote_people, oma_vote_places;
commit;
