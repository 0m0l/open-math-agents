import "server-only";
import { authEnabled, authSettings } from "@/lib/auth";
import { sha256Hex } from "@/lib/authcore";
import { deskAside } from "@/lib/db";
import { clientIpOf } from "@/lib/deskthrottle";
import { cachedJSON } from "@/lib/edgecache";
import { VOTE_ENABLED } from "@/lib/flags";
import { isVoteError, type MyVotes, type VoteError, type VoteTotals } from "@/lib/votecore";
import { VOTE_IDS } from "@/lib/votefields";

/**
 * Votes for the next fields, the Worker side (rules in lib/votecore.ts, storage in supabase/migrations/054_field_votes.sql).
 * Who votes for what is private: every call about a person names the open session and nothing else; the public one gives sums.
 *
 * Calls of the accounts' database: 1 to read one's own votes, 1 to change one. The totals are one call at most about once a minute for
 * the whole network, made by a reader and never by the cron: one small copy (about 2 KB) in KV and in each data centre
 * (lib/edgecache.ts). All of them stay out of the desk's breaker (lib/db.ts deskAside).
 */
/** Voting itself needs sign-in; without it the page still shows the list. */
export const votingOpen = () => VOTE_ENABLED && authEnabled();

const TOTALS_S = 60, TOTALS_STALE_S = 240;
type Raw = { votes?: Record<string, unknown>; voters?: unknown; error?: string } | null;
export async function countVotes(): Promise<VoteTotals> {
  const r = await deskAside<Raw>("vote_totals", { known: VOTE_IDS }, 4000);
  if (!r || r.error || !r.votes || typeof r.votes !== "object" || !Number.isInteger(r.voters)) throw new Error("vote_totals: unexpected answer");
  // Only the fields of the list and only whole numbers, whatever the answer holds.
  const votes = Object.fromEntries(VOTE_IDS.flatMap((id) => { const n = Number(r.votes![id]); return Object.hasOwn(r.votes!, id) && Number.isInteger(n) && n > 0 ? [[id, n]] : []; }));
  return { votes, voters: r.voters as number, at: Date.now() };
}
/** The totals, at most five minutes old, or null when they cannot be read (the page says so; never zeros in their place). */
export async function voteTotals(): Promise<VoteTotals | null> {
  try {
    return await cachedJSON("vote-totals:v1", TOTALS_S, countVotes, { staleFor: TOTALS_STALE_S, global: true });
  } catch {
    console.error("vote: totals not read");
    return null;
  }
}

/** The same for /api/votes, which every reader of the home page may ask: "no answer" is kept for 30 seconds too, so that a database that
 * does not answer is not asked again by each of them. */
export const voteTotalsOrNot = () => cachedJSON<VoteTotals | null>("vote-answer:v1", 30, voteTotals);

async function ask<T extends { error?: string }>(fn: string, args: Record<string, unknown>): Promise<T | { error: VoteError }> {
  try {
    const r = await deskAside<T | null>(fn, args, 4000);
    if (r && !r.error) return r;
    return { error: isVoteError(r?.error) ? r.error : "unavailable" };
  } catch {
    console.error("vote: call failed", fn); // (the call only: never what somebody chose)
    return { error: "unavailable" };
  }
}
type Mine = MyVotes & { error?: string };
export const myVotes = (session: string) => ask<Mine>("vote_mine", { session, known: VOTE_IDS });

/** Where a request comes from, as a code that cannot be turned back without the site's secret and is another one each day. An IPv6
 * address counts by its first half: one home has that whole block. null without an address (local runs). */
export async function placeOf(h: { get(name: string): string | null }, secret: string, now = Date.now()): Promise<string | null> {
  const ip = clientIpOf(h)?.toLowerCase();
  if (!ip) return null;
  return (await sha256Hex(`vote-place|${secret}|${new Date(now).toISOString().slice(0, 10)}|${blockOf(ip)}`)).slice(0, 32);
}
function blockOf(ip: string): string {
  if (!ip.includes(":")) return ip;
  const mapped = /^::ffff:(\d+\.\d+\.\d+\.\d+)$/.exec(ip);
  if (mapped) return mapped[1];
  const [head, tail] = ip.split("::"), a = head ? head.split(":") : [], b = tail ? tail.split(":") : [];
  const all = tail === undefined ? a : [...a, ...Array<string>(Math.max(0, 8 - a.length - b.length)).fill("0"), ...b];
  return all.slice(0, 4).map((x) => x.replace(/^0+(?=.)/, "")).join(":");
}

export const setVote = async (session: string, field: string, on: boolean, h: { get(name: string): string | null }) =>
  ask<Mine>("vote_set", { session, field, on, known: VOTE_IDS, place: on ? await placeOf(h, authSettings().secret) : null });
