import "server-only";
import { authEnabled } from "@/lib/auth";
import { deskAside } from "@/lib/db";
import { followSwitch, isFollowError, type Follow, type FollowError, type FollowKind } from "@/lib/followcore";

/**
 * Following a problem or a person, the Worker side: the accounts' database (rules in lib/followcore.ts, what
 * is new in lib/follownews.ts, storage in supabase/migrations/048_account_follow.sql).
 * Who follows what is private: every call names the open session and nothing else, and no page or answer says it to anyone else.
 *
 * Calls of the accounts' database: 1 to read or change one follow; 2 for the Following page (the list, then "seen"), after the
 * session's own. They stay out of the desk's breaker (lib/db.ts deskAside). The news come from the lists that every page
 * shares (credited results, steps, open pull requests), gone through once however many are followed, and one D1 query for
 * the site's own files, only when a problem is followed: at most 5 receipts for each of at most 400 paths, by index.
 * GitHub is never asked.
 */
export const followEnabled = () => followSwitch() && authEnabled();

type Answer = { following?: boolean; error?: string };
export async function ask<T extends { error?: string }>(fn: string, args: Record<string, unknown>): Promise<T | { error: FollowError }> {
  try {
    const r = await deskAside<T | null>(fn, args, 4000);
    if (r && !r.error) return r;
    return { error: isFollowError(r?.error) ? r.error : "unavailable" };
  } catch {
    console.error("follow: call failed", fn); // (the call only: never what somebody follows)
    return { error: "unavailable" };
  }
}

export const readFollow = (session: string, t: { kind: FollowKind; target: string }) => ask<Answer>("follow_state", { session, kind: t.kind, target: t.target });
export const setFollow = (session: string, t: { kind: FollowKind; shown: string }, on: boolean) => ask<Answer>("follow_set", { session, kind: t.kind, shown: t.shown, on });

type List = { since: string | null; items: Follow[]; error?: string };
export async function followList(session: string): Promise<List | null> {
  const r = await ask<List>("follow_list", { session });
  return "items" in r && Array.isArray(r.items) ? r : null;
}
