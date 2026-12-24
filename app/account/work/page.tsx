import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound, redirect } from "next/navigation";
import { Suspense } from "react";
import { LangArrived } from "@/components/AccountLang";
import SignedIn from "@/components/SignedIn";
import WorkAnchor from "@/components/WorkAnchor";
import WorkLoading from "@/components/WorkLoading";
import type { WorkQuery } from "@/components/WorkView";
import { accountFromCookieValue, authEnabled, authSettings, linkState, type Account } from "@/lib/auth";
import { claimedHandle, SESSION_COOKIE, sessionIdHash, type AuthConfig } from "@/lib/authcore";
import { accountFast, workEnabled } from "@/lib/workflag";

// Per visitor (reads the session cookie): never stored by the page cache (worker/entry.ts skips everything under /account).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Your work", robots: { index: false, follow: false } };

// The catalogue, the reviews and the reads (about 20 MB of text): loaded beside the session check, not before the page starts.
const load = () => Promise.all([import("@/components/WorkView"), import("@/lib/work")]);

/** What the signed-in person has waiting and has done. The handle comes from their linked GitHub login, never from the address (?show= and ?page= only turn the pages of the list). */
export default async function WorkPage({ searchParams }: { searchParams: Promise<WorkQuery> }) {
  if (!workEnabled() || !authEnabled()) notFound();
  const cfg = authSettings(), fast = accountFast(), cookie = (await cookies()).get(SESSION_COOKIE)?.value;
  const session = accountFromCookieValue(cookie, cfg);
  // What is the same for everyone can be read meanwhile, but only for a cookie this site signed: a made-up one costs nothing.
  if (fast && await sessionIdHash(cfg.secret, cookie)) load().then(([, w]) => w.warmWork()).catch(() => undefined); // (a failure is met again below)
  const me = await session;
  if (!me) redirect("/login");
  const handle = claimedHandle(me.account.identities);
  if (fast && handle) {
    // Who is there is known: the page is sent now, and what it shows as soon as that is read.
    return <><SignedIn on /><LangArrived session={me.idHash} /><Suspense fallback={<WorkLoading handle={handle} />}><Soon handle={handle} account={me.account} cfg={cfg} query={searchParams} /></Suspense></>;
  }
  const [{ default: WorkView, WorkConfirm, WorkUnlinked }, { confirmName, readWork }] = await load();
  if (!handle) {
    const linked = me.account.identities.some((i) => i.provider === "github"), canLink = cfg.providers.some((p) => p.id === "github");
    const proof = canLink && !linked ? await linkState(me.idHash) : null;
    return <><SignedIn on /><LangArrived session={me.idHash} /><WorkUnlinked canLink={canLink} linked={linked} proof={!proof ? null : proof.may ? "now" : proof.password && cfg.passwords ? "password" : "again"} /></>;
  }
  const named = await confirmName(me.account.identities, handle, cfg);
  if (named !== "yes") return <><SignedIn on /><LangArrived session={me.idHash} /><WorkConfirm handle={handle} changed={named === "changed"} /></>;
  return <><SignedIn on /><LangArrived session={me.idHash} /><WorkView w={await readWork(handle, me.account.account)} q={await searchParams} /></>;
}

/** The same, in up to two steps: what matters most (points, proofs, pull requests), then the parts that took longer. */
async function Soon({ handle, account, cfg, query }: { handle: string; account: Account; cfg: AuthConfig; query: Promise<WorkQuery> }) {
  const [{ default: WorkView, WorkConfirm }, { confirmName, isLate, readWorkSoon }] = await load();
  const named = await confirmName(account.identities, handle, cfg);
  if (named !== "yes") return <WorkConfirm handle={handle} changed={named === "changed"} />;
  const { soon, whole } = readWorkSoon(handle, account.account);
  const [w, q] = [await soon, await query];
  const Whole = async () => <WorkView w={await whole()} q={q} />;
  return <>{isLate(w) ? <Suspense fallback={<WorkView w={w} q={q} />}><Whole /></Suspense> : <WorkView w={w} q={q} />}<WorkAnchor /></>;
}
