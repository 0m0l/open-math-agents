import type { Metadata } from "next";
import { notFound, redirect } from "next/navigation";
import { accountHome, type AccountQuery } from "@/lib/accounthome";
import { authEnabled } from "@/lib/auth";

// Never stored by the page cache (worker/entry.ts skips everything under /account).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Account settings", robots: { index: false, follow: false } };

/** No page of its own any more: leads to the settings at the end of /account/work, open. Emails already sent point here. The browser keeps
 * the part after "#" (#email) by itself, so none is given (components/AccountOpen.tsx goes to the settings when there is none). */
export default async function Settings({ searchParams }: { searchParams: Promise<AccountQuery> }) {
  if (!authEnabled()) notFound();
  redirect(accountHome(await searchParams, true));
}
