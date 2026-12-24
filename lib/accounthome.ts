/**
 * Where /account and /account/settings lead (their page.tsx). There is one page for a signed-in person, /account/work: who is there,
 * their figures and work, and at its end the folded "Account settings". What is said after a change (a login linked, a password, an address or a
 * language saved, or why not) is said at the top of that page, with the settings open.
 * The routes under /api and the emails already sent go on pointing to /account and /account/settings. Pure, so
 * tests/account-home.test.mjs runs it as is.
 */
export const ACCOUNT_WORK_PAGE = "/account/work";
/** The id is inside the folded part: a browser that is sent to it opens it, without any script. */
export const ACCOUNT_SETTINGS = `${ACCOUNT_WORK_PAGE}#settings`;

const SAID = ["error", "linked", "done", "mail", "language"] as const;
export type AccountQuery = Partial<Record<(typeof SAID)[number] | "settings", string | string[]>>;

/** The page never leads back here, so this cannot go round. `settings`: the person asked for the settings, which are then open. */
export function accountHome(q: AccountQuery, settings = false): string {
  const said = new URLSearchParams();
  for (const k of SAID) { const v = q[k]; if (typeof v === "string" && /^[a-z_]{1,40}$/.test(v)) said.set(k, v); }
  if (settings && said.size === 0) said.set("settings", "open");
  return said.size > 0 ? `${ACCOUNT_WORK_PAGE}?${said}` : ACCOUNT_WORK_PAGE;
}

/** Whether the settings are open when the page arrives: something was just changed there, or they were asked for. */
export const settingsOpen = (q: AccountQuery): boolean => accountHome(q, q.settings === "open") !== ACCOUNT_WORK_PAGE;
