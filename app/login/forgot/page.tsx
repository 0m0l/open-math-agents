import type { Metadata } from "next";
import { notFound } from "next/navigation";
import { IdentifierField } from "@/components/PasswordFields";
import { mailReady } from "@/lib/accountmail";
import { authSettings } from "@/lib/auth";
import { errorMessage } from "@/lib/authcore";
import { tr, tx } from "@/lib/i18n";

// Under /login: never stored by the page cache (worker/entry.ts).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Forgot your password", robots: { index: false, follow: false } };

type Props = { searchParams: Promise<{ error?: string | string[]; sent?: string | string[] }> };

/** Asks for a reset link. The answer is the same whether or not the identifier exists. 404 while passwords or mail are off. */
export default async function Forgot({ searchParams }: Props) {
  if (!authSettings().passwords || !mailReady()) notFound();
  const q = await searchParams;
  const message = errorMessage(typeof q.error === "string" ? q.error : null);
  return (
    <main className="wrap prose" style={{ maxWidth: 640 }}>
      <h1 {...tx("Forgot your password")} />
      {message && <p className="callout" role="alert" {...tx(message)} />}
      {q.sent === "1" ? (
        <p className="callout" role="status" {...tx("If that identifier exists and its account has a confirmed email address, a link has been sent to it. It works once, for 30 minutes. Nothing after ten minutes, not even in the spam folder? Then either there is no such address, or several messages were already sent to it today: use one of them, or try again tomorrow.")} />
      ) : (
        <form method="post" action="/api/auth/password/forgot">
          <IdentifierField />
          <button type="submit" className="btn" {...tx("Send me a link")} />
        </form>
      )}
      <p {...tr("If GitHub is linked to your account, you can simply <a>log in with GitHub</a>.", { a: "/login" })} />
    </main>
  );
}
