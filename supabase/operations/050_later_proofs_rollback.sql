-- Undo of 050_later_proofs.sql. Idempotent; loses nothing. Set NEXT_PUBLIC_RANKINGS to "0" and deploy first.
begin;
set local lock_timeout = '3s';
do $u$ declare d text := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure); d2 text; begin
  d2 := replace(d, $y$    when 'later_proofs' then
      return oma_later_proofs();
$y$, '');
  if d2 = d and position('later_proofs' in d) > 0 then raise exception 'later_proofs branch not found as written'; end if;
  if d2 <> d then execute d2; end if;
end $u$;
drop function if exists oma_later_proofs();
commit;
