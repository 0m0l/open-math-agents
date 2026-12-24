import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound, redirect } from "next/navigation";
import FollowingView from "@/components/FollowingView";
import SignedIn from "@/components/SignedIn";
import { sessionFromCookieValue } from "@/lib/auth";
import { SESSION_COOKIE } from "@/lib/authcore";
import { followEnabled } from "@/lib/follow";
import { isFollowError, notSaved } from "@/lib/followcore";
import { followTitle, readFollowing } from "@/lib/follownews";

// Per visitor (reads the session cookie): never stored by the page cache (worker/entry.ts skips everything under /account).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Following", robots: { index: false, follow: false } };

/** What the signed-in person follows. The session says whose list it is; nothing in the address does. */
export default async function Following({ searchParams }: { searchParams: Promise<{ error?: string | string[] }> }) {
  if (!followEnabled()) notFound();
  const { me, unread } = await sessionFromCookieValue((await cookies()).get(SESSION_COOKIE)?.value);
  if (!me) redirect(unread ? "/login?error=unread" : "/login");
  const { error } = await searchParams;
  return <><SignedIn on /><FollowingView page={await readFollowing(me.idHash)} title={followTitle} message={isFollowError(error) ? notSaved(error) : null} /></>;
}
