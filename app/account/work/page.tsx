import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound, redirect } from "next/navigation";
import SignedIn from "@/components/SignedIn";
import WorkView, { WorkConfirm, WorkUnlinked, type WorkQuery } from "@/components/WorkView";
import { accountFromCookieValue, authEnabled, authSettings } from "@/lib/auth";
import { claimedHandle, SESSION_COOKIE } from "@/lib/authcore";
import { confirmName, readWork, workEnabled } from "@/lib/work";

// Per visitor (reads the session cookie): never stored by the page cache (worker/entry.ts skips everything under /account).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Your work", robots: { index: false, follow: false } };

/** What the signed-in person has waiting and has done. The handle comes from their linked GitHub login, never from the address (?show= and ?page= only turn the pages of the list). */
export default async function WorkPage({ searchParams }: { searchParams: Promise<WorkQuery> }) {
  if (!workEnabled() || !authEnabled()) notFound();
  const cfg = authSettings();
  const me = await accountFromCookieValue((await cookies()).get(SESSION_COOKIE)?.value, cfg);
  if (!me) redirect("/login");
  const handle = claimedHandle(me.account.identities);
  if (!handle) return <><SignedIn on /><WorkUnlinked canLink={cfg.providers.some((p) => p.id === "github")} linked={me.account.identities.some((i) => i.provider === "github")} /></>;
  const named = await confirmName(me.account.identities, handle, cfg);
  if (named !== "yes") return <><SignedIn on /><WorkConfirm handle={handle} changed={named === "changed"} /></>;
  return <><SignedIn on /><WorkView w={await readWork(handle, me.account.account)} q={await searchParams} /></>;
}
