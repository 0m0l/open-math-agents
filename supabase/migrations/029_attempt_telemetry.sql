-- Per-lease agent telemetry. Token counts are optional because agent runtimes do not expose a common usage API.
create table if not exists oma_attempt_telemetry (
  lease_id uuid primary key references oma_leases(id),
  problem_id text not null,
  handle text not null,
  model text,
  input_tokens bigint check (input_tokens is null or input_tokens between 0 and 1000000000),
  output_tokens bigint check (output_tokens is null or output_tokens between 0 and 1000000000),
  lean_verification_attempts integer not null default 0 check (lean_verification_attempts >= 0),
  failure_categories text[] not null default '{}',
  outcome text check (outcome is null or outcome in ('submitted', 'released')),
  started_at timestamptz not null,
  completed_at timestamptz,
  duration_seconds integer check (duration_seconds is null or duration_seconds >= 0),
  updated_at timestamptz not null default now()
);
create index if not exists oma_attempt_telemetry_problem on oma_attempt_telemetry (problem_id, started_at desc);
create index if not exists oma_attempt_telemetry_model on oma_attempt_telemetry (model, started_at desc);
alter table oma_attempt_telemetry enable row level security;
revoke all on oma_attempt_telemetry from public, anon, authenticated;

create or replace function oma_attempt_telemetry_record(
  p_lease uuid, p_lean_attempt_delta integer, p_input_tokens bigint, p_output_tokens bigint,
  p_model text, p_failure_category text, p_finish boolean, p_outcome text
) returns json language plpgsql security definer set search_path = public, pg_temp as $$
declare v oma_leases;
begin
  select * into v from oma_leases where id = p_lease;
  if not found then return json_build_object('error', 'unknown_lease'); end if;
  if p_lean_attempt_delta not between 0 and 1
     or p_input_tokens < 0 or p_input_tokens > 1000000000
     or p_output_tokens < 0 or p_output_tokens > 1000000000
     or (p_failure_category is not null and p_failure_category not in ('lint','compile','timeout','forbidden_axiom','checker_fault'))
     or (p_finish and p_outcome not in ('submitted','released')) then
    return json_build_object('error', 'bad_telemetry');
  end if;
  insert into oma_attempt_telemetry (
    lease_id, problem_id, handle, model, input_tokens, output_tokens, lean_verification_attempts,
    failure_categories, outcome, started_at, completed_at, duration_seconds
  ) values (
    v.id, v.problem_id, v.handle, nullif(left(p_model, 80), ''), p_input_tokens, p_output_tokens,
    p_lean_attempt_delta, case when p_failure_category is null then '{}' else array[p_failure_category] end,
    case when p_finish then p_outcome end, v.created_at,
    case when p_finish then now() end,
    case when p_finish then greatest(0, floor(extract(epoch from now() - v.created_at))::integer) end
  ) on conflict (lease_id) do update set
    model = coalesce(excluded.model, oma_attempt_telemetry.model),
    input_tokens = coalesce(excluded.input_tokens, oma_attempt_telemetry.input_tokens),
    output_tokens = coalesce(excluded.output_tokens, oma_attempt_telemetry.output_tokens),
    lean_verification_attempts = oma_attempt_telemetry.lean_verification_attempts + excluded.lean_verification_attempts,
    failure_categories = (select coalesce(array_agg(distinct c), '{}') from unnest(oma_attempt_telemetry.failure_categories || excluded.failure_categories) c),
    outcome = coalesce(excluded.outcome, oma_attempt_telemetry.outcome),
    completed_at = coalesce(oma_attempt_telemetry.completed_at, excluded.completed_at),
    duration_seconds = coalesce(oma_attempt_telemetry.duration_seconds, excluded.duration_seconds),
    updated_at = now();
  return json_build_object('ok', true);
end $$;
revoke all on function oma_attempt_telemetry_record(uuid, integer, bigint, bigint, text, text, boolean, text) from public, anon, authenticated;
grant execute on function oma_attempt_telemetry_record(uuid, integer, bigint, bigint, text, text, boolean, text) to service_role;

-- Extend the existing secret-gated dispatcher without replacing any of its current branches.
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'attempt_telemetry' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'attempt_telemetry' then
      return oma_attempt_telemetry_record((a->>'lease')::uuid, coalesce((a->>'lean_attempt_delta')::int, 0),
        (a->>'input_tokens')::bigint, (a->>'output_tokens')::bigint, a->>'model', a->>'failure_category',
        coalesce((a->>'finish')::boolean, false), a->>'outcome');
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;
