import { rememberPage } from "@/lib/backto";
import { isVoteError, type MyVotes, type VoteError } from "@/lib/votecore";

/** The votes for the next fields, the browser's side: what /vote (components/VoteBoard.tsx) and the home page (VoteHomeCards.tsx) both do. */
const URL_MINE = "/api/account/votes";

/** One's own votes, or why not. */
export async function readMine(): Promise<MyVotes | VoteError> {
  try {
    return await answer(await fetch(URL_MINE, { headers: { Accept: "application/json" } }));
  } catch { return "unavailable"; }
}
/** Votes (on) or takes a vote back: one's votes after it, or why not. */
export async function sendVote(field: string, on: boolean): Promise<MyVotes | VoteError> {
  try {
    return await answer(await fetch(URL_MINE, { method: "POST", headers: { Accept: "application/json" }, body: new URLSearchParams({ do: on ? "vote" : "take-back", field }) }));
  } catch { return "unavailable"; }
}
async function answer(r: Response): Promise<MyVotes | VoteError> {
  const a = (await r.json().catch(() => null)) as (Partial<MyVotes> & { error?: string }) | null;
  if (r.ok && Array.isArray(a?.votes)) return { votes: a.votes, young: a.young === true };
  return isVoteError(a?.error) ? a.error : "unavailable";
}

/** To the login page, and back to this place of this page afterwards (lib/backto.ts keeps the address in this tab). */
export function logIn(place?: string): void {
  if (place) window.history.replaceState(window.history.state, "", `#${place}`);
  rememberPage();
  location.assign("/login");
}

/**
 * A field pressed on the home page by somebody who is not logged in: kept in this tab only, for the 15 minutes a login may take, and used
 * once. No address carries it: a link can bring anybody to the page, but never make them vote.
 */
const KEY = "lts-vote", KEEP_MS = 15 * 60_000;
export type Waiting = { field: string; three: string[] };
export function keepVote(field: string, three: string[]): void {
  try { sessionStorage.setItem(KEY, JSON.stringify({ field, three, at: Date.now() })); } catch { /* the login then only comes back */ }
}
/** Gives it once: it is gone from the tab before anything is sent. Come back without a login, it is forgotten. */
export function takeVote(signedIn: boolean): Waiting | null {
  try {
    const kept = JSON.parse(sessionStorage.getItem(KEY) ?? "null") as { field?: unknown; three?: unknown; at?: unknown } | null;
    if (!kept) return null;
    sessionStorage.removeItem(KEY);
    const age = Date.now() - Number(kept.at);
    if (!signedIn || !(age >= 0 && age < KEEP_MS) || typeof kept.field !== "string" || !Array.isArray(kept.three)) return null;
    const three = kept.three.filter((x): x is string => typeof x === "string");
    return three.includes(kept.field) ? { field: kept.field, three } : null;
  } catch { return null; }
}
