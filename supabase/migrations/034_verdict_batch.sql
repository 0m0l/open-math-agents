-- Bulk verdict writes: one RPC/transaction, with a savepoint and durable acknowledgement per item.
-- Apply before enabling OMA_CREDIT_BATCH. The existing oma_api and single verdict route are unchanged.
begin;
create table if not exists public.oma_credit_batch_receipts (
  key text primary key,
  result jsonb not null,
  created_at timestamptz not null default now()
);
alter table public.oma_credit_batch_receipts enable row level security;
revoke all on public.oma_credit_batch_receipts from public, anon, authenticated;

create or replace function public.oma_verdict_batch(p_secret text, p_items jsonb)
returns jsonb language plpgsql security definer set search_path = public, pg_temp as $$
declare
  item jsonb; a jsonb; fn text; k text; answer jsonb; results jsonb := '[]'::jsonb;
begin
  -- Same acceptance predicate as oma_api after 006_rotation and 008_hashed_secret.
  if p_secret is null or not (
    exists(select 1 from oma_private.config where key in ('api_secret', 'api_secret_next') and value = p_secret and length(value) >= 32)
    or exists(select 1 from oma_private.config where key = 'api_secret_sha256' and length(p_secret) >= 32
              and value = encode(sha256(convert_to(p_secret, 'UTF8')), 'hex'))
  ) then raise exception 'forbidden' using errcode = '42501'; end if;
  if jsonb_typeof(p_items) is distinct from 'array' then raise exception 'items must be an array'; end if;
  if jsonb_array_length(p_items) not between 1 and 500 then raise exception 'expected 1-500 items'; end if;
  for item in select value from jsonb_array_elements(p_items) loop
    begin
      fn := item->>'fn'; a := item->'args';
      if fn is null or fn not in ('verdict2', 'verdict3', 'register_reduction', 'log')
         or jsonb_typeof(a) is distinct from 'object'
         or (fn = 'log' and coalesce(a->>'kind', '') not in ('formalized', 'shorter')) then
        raise exception 'invalid credit operation';
      end if;
      -- Include arguments: a later correction can raise points through the existing MAX rule.
      -- Equal replays (including duplicates within this transaction) reuse their durable result.
      k := md5(jsonb_build_object('fn', fn, 'args', a)::text);
      perform pg_advisory_xact_lock(hashtextextended(k, 0));
      answer := null;
      select result into answer from oma_credit_batch_receipts where key = k;
      if answer is null then
        begin
          answer := oma_api(p_secret, fn, a::json)::jsonb;
        exception when others then
          -- Match the single route's helper-credit fallback, but never turn a store outage into success.
          if fn <> 'verdict3' or left(sqlstate, 2) in ('08', '40', '53', '57', '58') then raise; end if;
          answer := oma_api(p_secret, 'verdict2', a::json)::jsonb;
        end;
        if answer->>'ok' = 'true' then
          insert into oma_credit_batch_receipts(key, result) values (k, answer);
        end if;
      end if;
      results := results || jsonb_build_array(jsonb_build_object('status', 200, 'body', answer));
    exception when others then
      -- This item's effects rolled back. Other valid items may still commit; failed items remain retryable.
      results := results || jsonb_build_array(jsonb_build_object('status', 503, 'body', jsonb_build_object('error', 'desk_unavailable')));
    end;
  end loop;
  return results;
end $$;
revoke all on function public.oma_verdict_batch(text, jsonb) from public;
grant execute on function public.oma_verdict_batch(text, jsonb) to anon, authenticated, service_role;
commit;
