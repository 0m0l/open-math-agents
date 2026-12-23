import type { Identity } from "./authcore";

/**
 * A GitHub name held here for nobody (oma_github_names, subject '0') and the account that logs in under it: the rule,
 * without network or database (tests/auth.test.mjs). The Worker side is lib/heldname.ts.
 *
 * GitHub's answer at login says who has the name today. The name's credits are older, and a name can change hands on
 * GitHub, so the name is given only when the pull requests credited under it were written by this same user id.
 */

/** Whether this pull request, as GitHub gives it, was merged and written by this user id, which has this name today. */
export function wroteIt(pull: unknown, number: number, id: Pick<Identity, "subject" | "handle">): boolean {
  const p = pull as { number?: unknown; merged?: unknown; user?: { id?: unknown; login?: unknown; type?: unknown } | null } | null;
  const u = p?.user;
  return p?.number === number && p.merged === true && u?.type === "User" && typeof u.id === "number" && String(u.id) === id.subject
    && typeof u.login === "string" && !!id.handle && u.login.toLowerCase() === id.handle.toLowerCase();
}

export type HeldSteps = {
  /** The pull requests to read for this name; null when it is not held, or has none. */
  held: (name: string) => Promise<unknown>;
  /** Whether GitHub may be asked now. */
  may: (subject: string) => Promise<boolean>;
  /** A pull request of the repository as GitHub gives it; null when it gives none. */
  pull: (number: number) => Promise<unknown>;
  give: (name: string, subject: string, prs: number[]) => Promise<unknown>;
};

/** True when the name was given. Every pull request asked for must agree; anything missing or different leaves the name held. */
export async function settleHeld(id: Identity, steps: HeldSteps): Promise<boolean> {
  if (id.provider !== "github" || !id.handle || !/^[1-9]\d{0,19}$/.test(id.subject)) return false;
  const prs = await steps.held(id.handle);
  if (!Array.isArray(prs) || prs.length < 1 || prs.length > 3 || !prs.every((n): n is number => Number.isSafeInteger(n) && n > 0)) return false;
  if (!(await steps.may(id.subject))) return false;
  const read = await Promise.all(prs.map((n) => steps.pull(n)));
  if (!read.every((p, i) => wroteIt(p, prs[i], id))) return false;
  return ((await steps.give(id.handle, id.subject, prs)) as { ok?: unknown } | null)?.ok === true;
}
