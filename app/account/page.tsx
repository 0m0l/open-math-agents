import type { Metadata } from "next";
import { notFound, redirect } from "next/navigation";
import { accountHome, type AccountQuery } from "@/lib/accounthome";
import { authEnabled } from "@/lib/auth";

// Never stored by the page cache (worker/entry.ts skips everything under /account).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Your account", robots: { index: false, follow: false } };

/** Leads on at once, before anything is read, to the person's page, with what there is to say there (lib/accounthome.ts). That page
 * asks who is there, and sends whoever is not logged in to /login. */
export default async function Account({ searchParams }: { searchParams: Promise<AccountQuery> }) {
  if (!authEnabled()) notFound();
  redirect(accountHome(await searchParams));
}
