-- 041: the award log (public.oma_credit_awards): append-only, one row per award event, for "credited exactly once"
-- (tools/credit_check.py). 20 Dec 2026. PENDING REVIEW, NOT APPLIED. Idempotent (run twice: the same state).
--
-- Why (Codex + Neon review of live-prep-3 a4ebb677, P1): the award tables are current state, not award history:
--   - oma_reductions is keyed by id with "on conflict (id) do nothing": a pull request AND a receipt registering one
--     reduction keep ONE row, so the double award attempt is invisible;
--   - oma_solutions is one mutable row per pr_url (oma_verdict2 upserts verdict, agent, model, points): an award later
--     set to 'rejected' disappears from a "verdict = 'accepted'" read;
--   - oma_events 'formalized' / 'shorter' are kept once per (kind, problem, detail) since 035.
-- So the exactly-once check cannot be proven from them. This file adds an immutable log written by BEFORE INSERT
-- triggers on the three award tables: a BEFORE INSERT row trigger fires for every row an INSERT proposes, also one an
-- ON CONFLICT clause then skips or turns into an update, so every award call is logged, the skipped second reduction
-- included (kept = false: the store wrote no new row for it). The log row commits or rolls back with the award call
-- itself (same transaction; oma_verdict_batch's per-item savepoints included).
--
-- What it touches: one new table, its index, three trigger functions, four triggers (and a guard trigger on the log).
-- No existing function, row, default or grant changes. Nothing is ever deleted: no award, no point, no credit.
-- Backfill: every award already recorded (oma_solutions accepted, oma_reductions, oma_events formalized/shorter) is
-- logged once with backfilled = true and its own created_at, so the log is complete from its first day (the history
-- before it is what the tables hold now: an award withdrawn before this file is not in it).
--
-- Exactly once, by key: one row per award event = (source, problem_id, link): the same award sent again (a retry, a
-- replay, a receipt credited at acceptance and then landed under the same receipt link) is ONE row (on conflict do
-- nothing); two DIFFERENT sources for one path (a pull request and a receipt, two receipts) are two rows, which
-- tools/credit_check.py reports as bad. The log never refuses an award: refusing it here would fail the verdict call
-- (and a credit must never be lost); the double is reported, a person decides.
--
-- Apply as one transaction: `psql -1 -v ON_ERROR_STOP=1 -f supabase/pending-review/041_credit_awards.sql`.
-- Rollback: 041_credit_awards_rollback.sql (drops the triggers, functions and the log; no award table is touched).
-- Tested on a local PostgreSQL 16 (tests/test_credit_awards_migration.sh): applied twice, the four cases.

create table if not exists public.oma_credit_awards (
  id          bigserial primary key,
  source      text not null check (source in ('solution', 'closed', 'reduction', 'formalized', 'shorter')),
  problem_id  text not null,              -- the award's problem (a reduction: its id "<problem>.R<n>", as oma_reductions)
  link        text not null,              -- the credited link: pr_url / detail (a pull request or <site>/r/<seq>#<path>)
  handle      text,
  kept        boolean not null default true,  -- false: the award table wrote no new row (on conflict do nothing / update)
  backfilled  boolean not null default false,
  created_at  timestamptz not null default now()
);
create unique index if not exists oma_credit_awards_once on public.oma_credit_awards (source, problem_id, link);
create index if not exists oma_credit_awards_problem on public.oma_credit_awards (problem_id);
alter table public.oma_credit_awards enable row level security;
revoke all on public.oma_credit_awards from public, anon, authenticated;

-- Append-only: no update, no delete, no truncate, whoever asks (the owner drops the triggers first, on purpose).
create or replace function public.oma_credit_awards_frozen() returns trigger language plpgsql as $f$
begin
  raise exception 'oma_credit_awards is append-only (%)', tg_op using errcode = '42501';
end $f$;
drop trigger if exists oma_credit_awards_frozen on public.oma_credit_awards;
create trigger oma_credit_awards_frozen before update or delete on public.oma_credit_awards
  for each row execute function public.oma_credit_awards_frozen();
drop trigger if exists oma_credit_awards_frozen_t on public.oma_credit_awards;
create trigger oma_credit_awards_frozen_t before truncate on public.oma_credit_awards
  for each statement execute function public.oma_credit_awards_frozen();

create or replace function public.oma_credit_award_solution() returns trigger language plpgsql
  security definer set search_path = public, pg_temp as $f$
begin
  -- an INSERT (also one that ON CONFLICT turns into an update) or an UPDATE that makes the row accepted
  if new.verdict = 'accepted' and (tg_op = 'INSERT' or old.verdict is distinct from 'accepted') then
    insert into oma_credit_awards (source, problem_id, link, handle, kept)
      values (case when new.pr_url like '%#closed' then 'closed' else 'solution' end, new.problem_id, new.pr_url, new.handle,
              tg_op = 'UPDATE' or not exists (select 1 from oma_solutions s where s.pr_url = new.pr_url))
      on conflict (source, problem_id, link) do nothing;
  end if;
  return new;
end $f$;
drop trigger if exists oma_credit_award_solution on public.oma_solutions;
create trigger oma_credit_award_solution before insert on public.oma_solutions
  for each row execute function public.oma_credit_award_solution();
drop trigger if exists oma_credit_award_solution_u on public.oma_solutions;
create trigger oma_credit_award_solution_u before update of verdict on public.oma_solutions
  for each row execute function public.oma_credit_award_solution();

create or replace function public.oma_credit_award_reduction() returns trigger language plpgsql
  security definer set search_path = public, pg_temp as $f$
begin
  insert into oma_credit_awards (source, problem_id, link, handle, kept)
    values ('reduction', new.id, new.pr_url, new.handle, not exists (select 1 from oma_reductions r where r.id = new.id))
    on conflict (source, problem_id, link) do nothing;
  return new;
end $f$;
drop trigger if exists oma_credit_award_reduction on public.oma_reductions;
create trigger oma_credit_award_reduction before insert on public.oma_reductions
  for each row execute function public.oma_credit_award_reduction();

create or replace function public.oma_credit_award_event() returns trigger language plpgsql
  security definer set search_path = public, pg_temp as $f$
begin
  if new.kind in ('formalized', 'shorter') and new.detail is not null then
    insert into oma_credit_awards (source, problem_id, link, handle, kept)
      values (new.kind, new.problem_id, new.detail, new.handle, not exists (select 1 from oma_events e
                where e.kind = new.kind and e.problem_id = new.problem_id and e.detail = new.detail))
      on conflict (source, problem_id, link) do nothing;
  end if;
  return new;
end $f$;
drop trigger if exists oma_credit_award_event on public.oma_events;
create trigger oma_credit_award_event before insert on public.oma_events
  for each row execute function public.oma_credit_award_event();

-- Backfill (once per award: on conflict do nothing; a second run adds nothing).
insert into public.oma_credit_awards (source, problem_id, link, handle, backfilled, created_at)
  select case when s.pr_url like '%#closed' then 'closed' else 'solution' end, s.problem_id, s.pr_url, s.handle, true, s.created_at
    from public.oma_solutions s where s.verdict = 'accepted'
  on conflict (source, problem_id, link) do nothing;
insert into public.oma_credit_awards (source, problem_id, link, handle, backfilled, created_at)
  select 'reduction', r.id, r.pr_url, r.handle, true, r.created_at from public.oma_reductions r
  on conflict (source, problem_id, link) do nothing;
insert into public.oma_credit_awards (source, problem_id, link, handle, backfilled, created_at)
  select e.kind, e.problem_id, e.detail, e.handle, true, e.created_at from public.oma_events e
   where e.kind in ('formalized', 'shorter') and e.detail is not null
  on conflict (source, problem_id, link) do nothing;
