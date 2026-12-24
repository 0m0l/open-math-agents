import type { Metadata } from "next";
import { notFound } from "next/navigation";
import LinkToken from "@/components/LinkToken";
import { PasswordField } from "@/components/PasswordFields";
import { mailReady } from "@/lib/accountmail";
import { authSettings } from "@/lib/auth";
import { errorMessage } from "@/lib/authcore";

// Under /login: never stored by the page cache (worker/entry.ts). The link's token is after a "#", so this page's code and
// the server's logs never see it: components/LinkToken.tsx puts it in the form.
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Choose a new password", robots: { index: false, follow: false }, referrer: "same-origin" };

type Props = { searchParams: Promise<{ error?: string | string[] }> };

/** The page of a reset link. Opening it spends nothing (mail programs open links by themselves): only the form does. */
export default async function Reset({ searchParams }: Props) {
  if (!authSettings().passwords || !mailReady()) notFound();
  const q = await searchParams;
  const message = errorMessage(typeof q.error === "string" ? q.error : null);
  return (
    <main className="wrap prose" style={{ maxWidth: 640 }}>
      <h1>Choose a new password</h1>
      {message && <p className="callout" role="alert">{message}</p>}
      <LinkToken name="token" field="token" action="/api/auth/password/reset"
        none={<p>This link is incomplete. Open it again from the message, or <a href="/login/forgot">ask for a new one</a>.</p>}>
        <PasswordField name="new_password" label="New password" fresh help />
        <PasswordField name="again" label="New password, again" fresh />
        <button type="submit" className="btn">Save</button>
        <p className="sub" style={{ marginTop: 14 }}>Every browser logged in to this account is then logged out.</p>
      </LinkToken>
    </main>
  );
}
