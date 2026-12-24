import type { Metadata } from "next";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import LinkToken from "@/components/LinkToken";
import { mailLinksOpen } from "@/lib/accountmail";
import { TOKEN } from "@/lib/mailcore";

// Where the links of the emails lead. Never cached (worker/entry.ts skips /account). Opening it changes nothing: the button
// does. A confirmation's token is after a "#" (components/LinkToken.tsx): the server's logs never see it. A stop link has
// its token in the address, as mail programs' own unsubscribe needs (RFC 8058): all it can do is turn those emails off.
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Email", robots: { index: false, follow: false }, referrer: "same-origin" };

const DONE: Record<string, [string, string]> = {
  confirmed: ["Your address is confirmed", "It can now be used to reset your password. In your account settings, a box says whether we email you when your pull requests and proofs are accepted."],
  stopped: ["These emails are off", "You will get no more emails about accepted pull requests and proofs. You can turn them on again in your account settings."],
  invalid: ["This link does not work", "It was used already, is too old, was replaced by a newer one, or the account's password was changed since. You can ask for another in your account settings."],
  unavailable: ["Please try again", "The site could not do this just now. The link still works: open it again in a minute."],
};

export default async function Email({ searchParams }: { searchParams: Promise<Record<string, string | string[] | undefined>> }) {
  if (!mailLinksOpen()) notFound();
  const q = await searchParams;
  const token = (v: unknown) => (typeof v === "string" && TOKEN.test(v) ? v : null);
  const stop = token(q.stop), done = typeof q.done === "string" && Object.hasOwn(DONE, q.done) ? DONE[q.done] : null;
  if (!stop && !done) return (
    <main className="wrap prose" style={{ maxWidth: 720 }}>
      <h1>Confirm your email address</h1>
      <LinkToken name="confirm" field="t" action="/api/mail/confirm"
        none={<p>This link is incomplete. Open it again from the message, or ask for another in <Link href="/account/work?settings=open#email">your account settings</Link>.</p>}>
        <p>This makes the address part of your account.</p>
        <button type="submit" className="btn primary">Confirm this address</button>
      </LinkToken>
    </main>
  );
  const [title, text] = stop ? ["Stop these emails?", "You will get no more emails about accepted pull requests and proofs. Your proofs and points do not change."]
    : done ?? DONE.invalid;
  return (
    <main className="wrap prose" style={{ maxWidth: 720 }}>
      <h1>{title}</h1>
      <p>{text}</p>
      {stop ? (
        <form method="post" action="/api/mail/unsubscribe">
          <input type="hidden" name="t" value={stop} />
          <button type="submit" className="btn primary">Stop these emails</button>
        </form>
      ) : <p><Link href="/account/work?settings=open#email">Account settings</Link></p>}
    </main>
  );
}
