import type { Metadata } from "next";
import { notFound } from "next/navigation";
import LinkToken from "@/components/LinkToken";
import { PasswordField } from "@/components/PasswordFields";
import { mailReady } from "@/lib/accountmail";
import { authSettings } from "@/lib/auth";
import { errorMessage } from "@/lib/authcore";
import { N, tr, tx } from "@/lib/i18n";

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
      <h1 {...tx("Choose a new password")} />
      {message && <p className="callout" role="alert" {...tx(message)} />}
      <LinkToken name="token" field="token" action="/api/auth/password/reset"
        none={<p {...tr("This link is incomplete. Open it again from the message, or <a>ask for a new one</a>.", { a: "/login/forgot" })} />}>
        <PasswordField name="new_password" label={N("New password")} fresh help />
        <PasswordField name="again" label={N("New password, again")} fresh />
        <button type="submit" className="btn" {...tx("Save")} />
        <p className="sub" style={{ marginTop: 14 }} {...tx("Every browser logged in to this account is then logged out.")} />
      </LinkToken>
    </main>
  );
}
