import type { Metadata } from "next";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import LinkToken from "@/components/LinkToken";
import { mailLinksOpen } from "@/lib/accountmail";
import { authSettings } from "@/lib/auth";
import { TOKEN } from "@/lib/mailcore";
import { N, texts, tx } from "@/lib/i18n";

// Where the links of the emails lead. Never cached (worker/entry.ts skips /account). Opening it changes nothing: the button
// does. A confirmation's token is after a "#" (components/LinkToken.tsx): the server's logs never see it. A stop link has
// its token in the address, as mail programs' own unsubscribe needs (RFC 8058): all it can do is turn those emails off.
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Email", robots: { index: false, follow: false }, referrer: "same-origin" };

const DONE: Record<string, [string, string]> = {
  confirmed: [N("Your address is confirmed"), N("In your account settings, a box says whether we email you when your pull requests and proofs are accepted.")],
  stopped: [N("These emails are off"), N("You will get no more emails about accepted pull requests and proofs. You can turn them on again in your account settings.")],
  invalid: [N("This link does not work"), N("It was used already, is too old, or was replaced by a newer one. You can ask for another in your account settings.")],
  unavailable: [N("Please try again"), N("The site could not do this just now. The link still works: open it again in a minute.")],
};
/** The same where accounts can have a password (AUTH_PASSWORDS): without one there is nothing to reset. */
const WITH_PASSWORDS: Record<string, string> = {
  confirmed: N("It can now be used to reset your password. In your account settings, a box says whether we email you when your pull requests and proofs are accepted."),
  invalid: N("It was used already, is too old, was replaced by a newer one, or the account's password was changed since. You can ask for another in your account settings."),
};

export default async function Email({ searchParams }: { searchParams: Promise<Record<string, string | string[] | undefined>> }) {
  if (!mailLinksOpen()) notFound();
  const q = await searchParams;
  const token = (v: unknown) => (typeof v === "string" && TOKEN.test(v) ? v : null);
  const stop = token(q.stop), done = typeof q.done === "string" && Object.hasOwn(DONE, q.done) ? q.done : null;
  const said = done && [DONE[done][0], (authSettings().passwords && WITH_PASSWORDS[done]) || DONE[done][1]];
  const cut = texts(["This link is incomplete. Open it again from the message, or ask for another in"]);
  if (!stop && !done) return (
    <main className="wrap prose" style={{ maxWidth: 720 }}>
      <h1 {...tx("Confirm your email address")} />
      <LinkToken name="confirm" field="t" action="/api/mail/confirm"
        none={<p {...cut.mark}>{`${cut.text[0]} `}<Link href="/account/work?settings=open#email" {...tx("your account settings")} />.</p>}>
        <p {...tx("This makes the address part of your account.")} />
        <button type="submit" className="btn primary" {...tx("Confirm this address")} />
      </LinkToken>
    </main>
  );
  const [title, text] = stop ? [N("Stop these emails?"), N("You will get no more emails about accepted pull requests and proofs. Your proofs and points do not change.")]
    : said ?? DONE.invalid;
  return (
    <main className="wrap prose" style={{ maxWidth: 720 }}>
      <h1 {...tx(title)} />
      <p {...tx(text)} />
      {stop ? (
        <form method="post" action="/api/mail/unsubscribe">
          <input type="hidden" name="t" value={stop} />
          <button type="submit" className="btn primary" {...tx("Stop these emails")} />
        </form>
      ) : <p><Link href="/account/work?settings=open#email" {...tx("Account settings")} /></p>}
    </main>
  );
}
