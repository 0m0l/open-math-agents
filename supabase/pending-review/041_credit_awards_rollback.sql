-- Rollback of 041_credit_awards.sql. PENDING REVIEW, NOT APPLIED. Idempotent. Drops the award log's triggers and
-- functions, then the log itself (it holds no award: the awards stay in oma_solutions, oma_reductions, oma_events,
-- untouched). Export the log first if its history is wanted (`\copy public.oma_credit_awards to 'awards_log.csv' csv
-- header`). Apply as one transaction: `psql -1 -v ON_ERROR_STOP=1 -f ...`.
drop trigger if exists oma_credit_award_solution on public.oma_solutions;
drop trigger if exists oma_credit_award_solution_u on public.oma_solutions;
drop trigger if exists oma_credit_award_reduction on public.oma_reductions;
drop trigger if exists oma_credit_award_event on public.oma_events;
drop function if exists public.oma_credit_award_solution();
drop function if exists public.oma_credit_award_reduction();
drop function if exists public.oma_credit_award_event();
drop table if exists public.oma_credit_awards;
drop function if exists public.oma_credit_awards_frozen();
