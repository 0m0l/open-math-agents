/**
 * Where /account leads (app/account/page.tsx). It has no content of its own: a person arrives on their work, and what is said after
 * a change (a login linked, a password, an address or a language saved, or why not) is shown on the settings page, where the change was made.
 * The routes under /api and the emails already sent go on pointing to /account. Pure, so tests/account-home.test.mjs runs it as is.
 */
export const ACCOUNT_SETTINGS = "/account/settings";
export const ACCOUNT_WORK_PAGE = "/account/work";

/** ACCOUNT_DIRECT "0" gives back the page of before: the settings at /account. */
export const accountDirect = () => process.env.ACCOUNT_DIRECT !== "0";

const SAID = ["error", "linked", "done", "mail", "language"] as const;
export type AccountQuery = Partial<Record<(typeof SAID)[number], string | string[]>>;

/** Neither page leads back to /account, so this cannot go round. `work`: the work page is on (lib/workflag.ts). */
export function accountHome(q: AccountQuery, work: boolean): string {
  const said = new URLSearchParams();
  for (const k of SAID) { const v = q[k]; if (typeof v === "string" && /^[a-z_]{1,40}$/.test(v)) said.set(k, v); }
  return said.size > 0 ? `${ACCOUNT_SETTINGS}?${said}` : work ? ACCOUNT_WORK_PAGE : ACCOUNT_SETTINGS;
}
