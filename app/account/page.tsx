import type { Metadata } from "next";
import { notFound, redirect } from "next/navigation";
import AccountSettings from "@/app/account/settings/page";
import { accountDirect, accountHome, type AccountQuery } from "@/lib/accounthome";
import { authEnabled } from "@/lib/auth";
import { workEnabled } from "@/lib/workflag";

// Never stored by the page cache (worker/entry.ts skips everything under /account).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Your account", robots: { index: false, follow: false } };

/** Leads on at once, before anything is read: to the person's work, or to the settings when there is something to say there
 * (lib/accounthome.ts). Those pages ask who is there, and send whoever is not logged in to /login. */
export default async function Account({ searchParams }: { searchParams: Promise<AccountQuery> }) {
  if (!authEnabled()) notFound();
  if (!accountDirect()) return <AccountSettings searchParams={searchParams} />;
  redirect(accountHome(await searchParams, workEnabled()));
}
