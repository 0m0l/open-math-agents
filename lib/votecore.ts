import { N } from "@/lib/i18n";

/**
 * Votes for the next fields: the rules and the words. Pure and client-safe. The list is in lib/votefields.ts, the calls of the
 * database in lib/vote.ts, the storage in supabase/migrations/054_field_votes.sql (the numbers below are written there too).
 */
export const VOTES_EACH = 3;
/** Votes added by one account in an hour, new voters of one internet address in a day, and the age from which an account counts. */
export const VOTE_HOUR = 60, VOTE_PLACE = 10, VOTE_AGE_H = 24;
/** Fewer voters than this: the votes are counted on the page, without percentages. */
export const VOTERS_MIN = 20;

/** What everybody sees: votes by field and how many people voted. at: when it was counted (ms). Nothing says who. */
export type VoteTotals = { votes: Record<string, number>; voters: number; at: number };
/** What one person sees of their own. young: the account is less than a day old, its votes count after that. */
export type MyVotes = { votes: string[]; young: boolean };

export type VoteError = "not_signed_in" | "full" | "too_fast" | "crowded" | "unknown" | "unavailable" | "forbidden";
export const VOTE_ERRORS: Record<VoteError, string> = {
  not_signed_in: N("Log in to vote."),
  full: N("You have used your 3 votes. Take one back first: press \"Voted\" on a field you chose."),
  too_fast: N("Too many changes in an hour. Try again later."),
  crowded: N("Many new people voted from your internet connection today. Try again tomorrow."),
  unknown: N("This field is no longer in the list. Reload the page."),
  unavailable: N("Your vote could not be saved just now. Try again in a few minutes."),
  forbidden: N("Your vote could not be saved. Reload the page and try again."),
};
export const isVoteError = (e: unknown): e is VoteError => typeof e === "string" && Object.hasOwn(VOTE_ERRORS, e);

export type Share = { id: string; votes: number; tenths: number; rank: number };
/**
 * The fields with the most votes first; a tie keeps the order of the list and shares its rank. tenths: the share of all votes in
 * tenths of a percent, rounded so that all of them add up to exactly 1000 (largest remainder), or all 0 without a vote.
 */
export function shares(ids: readonly string[], votes: Record<string, number>): Share[] {
  const rows = ids.map((id) => ({ id, votes: Object.hasOwn(votes, id) && votes[id] > 0 ? Math.floor(votes[id]) : 0, tenths: 0, rank: 0 }));
  const total = rows.reduce((a, r) => a + r.votes, 0);
  rows.sort((a, b) => b.votes - a.votes); // (stable: a tie stays in the order of the list)
  rows.forEach((r, i) => { r.rank = i && rows[i - 1].votes === r.votes ? rows[i - 1].rank : i + 1; });
  if (!total) return rows;
  for (const r of rows) r.tenths = Math.floor((r.votes * 1000) / total);
  const left = 1000 - rows.reduce((a, r) => a + r.tenths, 0);
  [...rows].sort((a, b) => ((b.votes * 1000) % total) - ((a.votes * 1000) % total)).slice(0, left).forEach((r) => { r.tenths++; });
  return rows;
}
