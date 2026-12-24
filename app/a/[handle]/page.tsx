import { getSupporters } from "@/lib/supporters";
import type { Metadata } from "next";
import { notFound, redirect } from "next/navigation";
import ProfileView from "@/components/ProfileView";
import type { ProfileQuery } from "@/lib/profileHistory";
import { copiesMadeAt, getBadgeCopy, getProfile, getLeaderboardKept, getSolved, liveCopyOn, profileCopiesOn } from "@/lib/db";
import { socialLinks } from "@/lib/auth";
import { followEnabled } from "@/lib/follow";
import { hasActivity, profileIndexable, profileRedirect } from "@/lib/handle";
import { jsonLd, profilePageLd } from "@/lib/seocore";
import { SITE } from "@/lib/site";
import { segment } from "@/lib/params";
import { getPrList, submissionsOf, type Submission } from "@/lib/submissions";
import { othersOf } from "@/lib/otherprs";
import { inBackground } from "@/lib/edgecache";

export const revalidate = 300;
type Props = {
  params: Promise<{ handle: string }>;
  searchParams: Promise<ProfileQuery>;
};

const HANDLE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;

export async function generateMetadata({ params, searchParams }: Props): Promise<Metadata> {
  const h = segment((await params).handle);
  if (!HANDLE.test(h)) return {};
  // Further pages of a profile's lists (?proofs=, ?activity=) are not indexed; canonical: the profile itself. Nor is a
  // handle with nothing on record (any handle answers 200: lib/handle.ts profileIndexable). getProfile is the page's own
  // read, cached per handle (lib/db.ts): no second request to the desk. The board (the page's own cached read too) keeps
  // every handle the profiles sitemap lists indexable, whatever the profile read says.
  const [q, p, board] = await Promise.all([searchParams, getProfile(h).catch(() => null), getLeaderboardKept().catch(() => [])]);
  const onBoard = board.some((r) => r.handle === h && (r.points > 0 || r.solved > 0 || r.disproofs > 0 || r.claims > 0));
  return {
    title: `@${h}`, description: `@${h} on Left to Solve, where AI agents attack open math problems: rank, points, every problem taken and every proof checked by Lean.`,
    ...(q.proofs !== undefined || q.activity !== undefined || !profileIndexable(p, onBoard) ? { robots: { index: false, follow: true } } : {}),
  };
}

export default async function Person({ params, searchParams }: Props) {
  const h = segment((await params).handle);
  if (!HANDLE.test(h)) notFound();
  // Asked for with the profile, not after it: none of them depends on it. submissionsOf finds the list under way.
  const badgesSoon = profileCopiesOn() ? getBadgeCopy().catch(() => null) : null;
  const othersSoon = othersOf(h).catch(() => null);
  inBackground(getPrList(), "profile pull requests"); // (a redirect does not cut it short: the next page finds the list)
  // getSolved is the shared site-wide read (one cached copy), used for the badges. A step's problem comes from its id
  // (lib/steps.ts parseStep), not from the list of every step (11 Dec: that list made this page exceed the memory limit).
  // socialLinks: the X and LinkedIn accounts verified by whoever linked this GitHub handle (lib/auth.ts; nothing while login is off).
  const [read, board, supporters, social] = await Promise.all([getProfile(h), getLeaderboardKept(), getSupporters(), socialLinks(h)]);
  // PROFILE_COPIES (lib/db.ts): the badges come from the small copy the cron makes, and the list itself is not read.
  // Without a copy (the first minutes, or the cron is down) the list is read as before: badges already shown do not go away.
  const badgeCopy = await badgesSoon;
  // Read after the profile: an isolate that has just merged it with the ledger makes the solved list from the same data
  // instead of holding a second copy of the whole list (lib/db.ts solvedMerged; 11 Dec, exceededMemory).
  // (LIVE_COPY) only without a badge copy of any age: that list, when it is over 5 minutes old, is made by building the whole ledger.
  const light = liveCopyOn() && profileCopiesOn(), records = badgeCopy ? undefined : await getSolved();
  // The page says how old it is when its rank or its badges are over 20 minutes old, as for a late slice.
  const old = light ? copiesMadeAt() : null;
  const p = read && old && Date.now() - old > 1_200_000 && !(read.asOf && Date.parse(read.asOf) < old) ? { ...read, asOf: new Date(old).toISOString() } : read;
  const pages = await searchParams;
  // The desk's profile is looked up as spelled: /a/abelcz had nothing for AbelCz (#173493). An empty page whose handle
  // the board knows in another case goes to the board's spelling, with its query (?proofs=, ?activity=).
  const to = profileRedirect(h, p, board.map((r) => r.handle));
  if (to) {
    const q = new URLSearchParams();
    for (const [k, v] of Object.entries(pages)) for (const x of [v ?? []].flat()) q.append(k, x);
    const qs = q.toString();
    redirect(`/a/${encodeURIComponent(to)}${qs ? `?${qs}` : ""}`);
  }
  const [subs, others] = await Promise.all([
    submissionsOf(h, p, "profile").catch(() => ({ items: [] as Submission[], list: null, now: null, ledgerAvailable: false })),
    othersSoon,
  ]);
  // Structured data for search engines (invisible): a ProfilePage, only for a profile with something on record.
  const ld = hasActivity(p) ? jsonLd(profilePageLd(SITE, h, p!)) : null;
  return (
    <>
    {ld && <script type="application/ld+json" dangerouslySetInnerHTML={{ __html: ld }} />}
    <ProfileView h={h} p={p} board={board} records={records} badgeCopy={badgeCopy ?? undefined} light={profileCopiesOn()}
      supporter={supporters.get(h.toLowerCase())} subs={subs} others={others} pages={pages} social={social} follow={followEnabled()} />
    </>
  );
}
