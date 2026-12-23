-- Offline PostgreSQL regression fixture for a scratch database with migrations through 034 applied.
-- Run manually with psql -v ON_ERROR_STOP=1 -f tests/credit-batch.sql; all test data is rolled back.
begin;
-- Isolate each supported configuration, including hashed-only deployments and in-flight rotation.
do $$
declare
  config_key text;
  secret text := repeat('b',32);
  candidate text;
  item jsonb;
  result jsonb;
begin
  foreach config_key in array array['api_secret', 'api_secret_next', 'api_secret_sha256'] loop
    delete from oma_private.config where key in ('api_secret', 'api_secret_next', 'api_secret_sha256');
    insert into oma_private.config(key,value) values
      (config_key, case when config_key = 'api_secret_sha256'
        then encode(sha256(convert_to(secret, 'UTF8')), 'hex') else secret end);
    item := jsonb_build_object('fn','log','args',jsonb_build_object('kind','formalized',
      'problem','batch-auth-test','handle','batch-test','detail','https://example.test/auth/' || config_key));
    -- Exercise both the outer batch guard and the inner oma_api call with no receipt from a prior configuration.
    result := oma_verdict_batch(secret, jsonb_build_array(item));
    if result->0->'body'->>'ok' is distinct from 'true'
       or oma_api(secret, 'log', (item->'args')::json)->>'ok' is distinct from 'true' then
      raise exception 'secret configuration rejected: %, %',config_key,result;
    end if;
    foreach candidate in array array[null::text, '', 'short', repeat('x',32)] loop
      begin
        perform oma_verdict_batch(candidate, jsonb_build_array(item));
        raise exception 'accepted invalid secret for %',config_key;
      exception when insufficient_privilege then null;
      end;
    end loop;
    -- A matching secret (or hash) shorter than 32 must still be refused.
    update oma_private.config set value = case when config_key = 'api_secret_sha256'
      then encode(sha256(convert_to('short', 'UTF8')), 'hex') else 'short' end where key = config_key;
    begin
      perform oma_verdict_batch('short', jsonb_build_array(item));
      raise exception 'accepted short configured secret for %',config_key;
    exception when insufficient_privilege then null;
    end;
  end loop;
  delete from oma_private.config where key in ('api_secret', 'api_secret_next', 'api_secret_sha256');
  insert into oma_private.config(key,value) values ('api_secret',secret), ('api_secret_next',repeat('n',32));
  foreach candidate in array array[secret, repeat('n',32)] loop
    result := oma_verdict_batch(candidate, jsonb_build_array(item));
    if result->0->'body'->>'ok' is distinct from 'true' then raise exception 'rotation rejected'; end if;
  end loop;
  perform oma_api(repeat('n',32), 'promote', '{}'::json);
  begin
    perform oma_verdict_batch(secret, jsonb_build_array(item));
    raise exception 'accepted revoked secret';
  exception when insufficient_privilege then null;
  end;
  result := oma_verdict_batch(repeat('n',32), jsonb_build_array(item));
  if result->0->'body'->>'ok' is distinct from 'true' then raise exception 'promoted secret rejected'; end if;
end $$;
delete from oma_private.config where key in ('api_secret', 'api_secret_next', 'api_secret_sha256');
insert into oma_private.config(key,value) values ('api_secret', repeat('b',32))
  on conflict(key) do update set value=excluded.value;
do $$
declare
  secret text := repeat('b',32);
  item jsonb := '{"fn":"log","args":{"kind":"formalized","problem":"batch-test","handle":"batch-test","detail":"https://example.test/batch-credit"}}';
  result jsonb;
  before_count bigint;
begin
  begin
    perform oma_verdict_batch('wrong', jsonb_build_array(item));
    raise exception 'accepted wrong secret';
  exception when insufficient_privilege then null;
  end;
  begin
    perform oma_verdict_batch(secret, '[]');
    raise exception 'accepted empty batch' using errcode='P0002';
  exception when raise_exception then null;
  end;
  begin
    perform oma_verdict_batch(secret, (select jsonb_agg(item) from generate_series(1,501)));
    raise exception 'accepted oversized batch' using errcode='P0002';
  exception when raise_exception then null;
  end;
  select count(*) into before_count from oma_events where detail='https://example.test/batch-credit';
  result := oma_verdict_batch(secret, jsonb_build_array(item, '{"fn":"invalid","args":{}}'::jsonb, item));
  if result->0->'body'->>'ok' is distinct from 'true' or result->1->>'status' is distinct from '503' or result->2->'body'->>'ok' is distinct from 'true' then
    raise exception 'wrong per-item outcomes: %',result;
  end if;
  result := oma_verdict_batch(secret, (select jsonb_agg(item) from generate_series(1,500)));
  if jsonb_array_length(result) <> 500 or exists(select 1 from jsonb_array_elements(result) r where r->'body'->>'ok' is distinct from 'true') then
    raise exception '500 item replay failed';
  end if;
  if (select count(*) from oma_events where detail='https://example.test/batch-credit') <> before_count+1 then
    raise exception 'duplicate event on replay';
  end if;
end $$;
rollback;
