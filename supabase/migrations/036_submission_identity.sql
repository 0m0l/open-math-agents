-- The private session lookup may vouch for a submitter only with the immutable GitHub
-- subject. The public profile and lists of linked identities still omit all provider IDs.
create or replace function public.oma_auth_session(p_id_hash text) returns json
language plpgsql stable security definer set search_path = public, pg_temp as $$
declare v_account uuid;
begin
  select account_id into v_account from oma_auth_sessions where id_hash = p_id_hash and expires_at > now();
  if v_account is null then return json_build_object('error', 'no_session'); end if;
  return json_build_object('account', v_account, 'identities', oma_auth_identities(v_account),
    'github_id', (select subject from oma_identities
        where account_id = v_account and provider = 'github' and handle is not null));
end $$;

revoke all on function public.oma_auth_session(text) from public, anon, authenticated;
grant execute on function public.oma_auth_session(text) to service_role;
