import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound, redirect } from "next/navigation";
import { Suspense } from "react";
import AccountOpen from "@/components/AccountOpen";
import AccountSettings, { AccountSaid, readSettings, type Settings } from "@/components/AccountSettings";
import Otherwise from "@/components/Otherwise";
import SignedIn from "@/components/SignedIn";
import SignOut from "@/components/SignOut";
import WorkAnchor from "@/components/WorkAnchor";
import WorkLoading from "@/components/WorkLoading";
import WorkUnlinked from "@/components/WorkUnlinked";
import type { WorkQuery } from "@/components/WorkView";
import { settingsOpen, type AccountQuery } from "@/lib/accounthome";
import { sessionFromCookieValue, authEnabled, authSettings, type Account } from "@/lib/auth";
import { claimedHandle, isProvider, PROVIDERS, SESSION_COOKIE, sessionIdHash, type AuthConfig } from "@/lib/authcore";
import { avatarUrl } from "@/lib/avatar";
import { tr, tx } from "@/lib/i18n";
import { signOutOn } from "@/lib/signout";
import { accountFast, workEnabled } from "@/lib/workflag";

// Per visitor (reads the session cookie): never stored by the page cache (worker/entry.ts skips everything under /account).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Your work", robots: { index: false, follow: false } };

// The catalogue, the reviews and the reads (about 20 MB of text): loaded beside the session check, not before the page starts.
const load = () => Promise.all([import("@/components/WorkView"), import("@/lib/work")]);
type Me = { idHash: string; account: Account };

/** The one page of a signed-in person: who is there, what they have waiting and have done, and at its end the settings of the account.
 * The handle comes from their linked GitHub login, never from the address (?show= and ?page= only turn the pages of the list; the rest
 * says what a change ended with, lib/accounthome.ts). The settings wait for none of the work, and are there when it cannot be read. */
export default async function WorkPage({ searchParams }: { searchParams: Promise<WorkQuery & AccountQuery> }) {
  if (!authEnabled()) notFound();
  const cfg = authSettings(), work = workEnabled(), fast = accountFast(), cookie = (await cookies()).get(SESSION_COOKIE)?.value;
  const session = sessionFromCookieValue(cookie, cfg);
  // What is the same for everyone can be read meanwhile, but only for a cookie this site signed: a made-up one costs nothing.
  if (work && fast && await sessionIdHash(cfg.secret, cookie)) load().then(([, w]) => w.warmWork()).catch(() => undefined); // (a failure is met again below)
  const { me, unread } = await session;
  if (!me) redirect(unread ? "/login?error=unread" : "/login");
  const handle = claimedHandle(me.account.identities), q = await searchParams, open = settingsOpen(q);
  // Open, or with nothing else to wait for: the settings are in the first bytes. Else the page goes first and they follow by themselves.
  const now = open || !work || !handle, reading = readSettings(me, cfg), s = now ? await reading : null;
  return (
    <main className="wrap profile">
      <SignedIn on />
      <Who me={me} handle={handle} own={s?.password?.identifier ?? null} />
      {s && <AccountSaid s={s} q={q} />}
      {!work ? null : handle
        ? <Otherwise instead={<Unread />}><Suspense fallback={<WorkLoading />}><Soon handle={handle} account={me.account} cfg={cfg} query={searchParams} fast={fast} /></Suspense></Otherwise>
        : <Unlinked s={s!} cfg={cfg} />}
      {s ? <AccountSettings me={me} cfg={cfg} s={s} query={searchParams} open={open || !work} />
        : <Otherwise instead={<p className="callout" role="status" {...tx("Your settings could not be read just now. Please try again in a few minutes.")} />}>
          <Suspense fallback={<p className="sub work-loading" role="status" {...tx("Account settings: being read…")} />}><Later me={me} cfg={cfg} reading={reading} query={searchParams} /></Suspense>
        </Otherwise>}
      <AccountOpen />
      {/* What is read later arrives in hidden blocks that a script puts in place. Without scripts they are shown where they are. */}
      <noscript><style>{'.work-loading{display:none}div[hidden][id^="S:"]{display:block!important;box-sizing:border-box;width:100%;max-width:1180px;margin:0 auto;padding:0 20px}'}</style></noscript>
    </main>
  );
}

/** Whose page this is, with the way to the settings and out. */
function Who({ me, handle, own }: { me: Me; handle: string | null; own: string | null }) {
  const ids = me.account.identities, name = ids.find((i) => i.name)?.name ?? own, out = signOutOn();
  const how = ids.map((i) => i.provider).filter(isProvider).map((p) => PROVIDERS[p].label);
  return (
    <section>
      <div className="eyebrow2" {...tx("Only you can see this page")} />
      <div className="signout-head">
        <div className="account-who">
          {/* eslint-disable-next-line @next/next/no-img-element */}
          {handle && <img src={avatarUrl(handle, 128)} alt="" width={64} height={64} />}
          <div>
            <h1 {...(handle ? { children: `@${handle}` } : tx("Your work"))} />
            <p className="sub"><span style={{ unicodeBidi: "isolate" }} {...(name ? tr("Logged in as <b>{who}</b>", {}, { who: name }) : tx("You are logged in"))} />{how.length > 0 && ` · ${how.join(", ")}`}</p>
          </div>
        </div>
        <div className="signout"><a className="btn" href="#settings" {...tx("Settings")} />{out && <SignOut />}</div>
      </div>
    </section>
  );
}

const Unread = () => <p className="callout" role="status" {...tx("Your work could not be read just now. Nothing is lost: reload in a minute.")} />;

async function Later({ me, cfg, reading, query }: { me: Me; cfg: AuthConfig; reading: Promise<Settings>; query: Promise<AccountQuery> }) {
  return <AccountSettings me={me} cfg={cfg} s={await reading} query={query} open={false} />;
}

/** No GitHub name for this login: nothing can be shown as theirs. Linking asks for the password or a recent login (lib/auth.ts linkState). */
function Unlinked({ s: { has, proof, ask }, cfg }: { s: Settings; cfg: AuthConfig }) {
  return <WorkUnlinked canLink={cfg.providers.some((p) => p.id === "github")} linked={has.has("github")} proof={!proof ? null : proof.may ? "now" : ask ? "password" : "again"} />;
}

/** The work, in up to two steps: what matters most (points, proofs, pull requests), then the parts that took longer (ACCOUNT_FAST). */
async function Soon({ handle, account, cfg, query, fast }: { handle: string; account: Account; cfg: AuthConfig; query: Promise<WorkQuery>; fast: boolean }) {
  const [{ default: WorkView, WorkConfirm }, { confirmName, isLate, readWork, readWorkSoon }] = await load();
  const named = await confirmName(account.identities, handle, cfg);
  if (named !== "yes") return <WorkConfirm handle={handle} changed={named === "changed"} />;
  if (!fast) return <><WorkView w={await readWork(handle, account.account)} q={await query} /><WorkAnchor /></>;
  const { soon, whole } = readWorkSoon(handle, account.account);
  const [w, q] = [await soon, await query];
  const Whole = async () => <WorkView w={await whole()} q={q} />;
  return <>{isLate(w) ? <Suspense fallback={<WorkView w={w} q={q} />}><Whole /></Suspense> : <WorkView w={w} q={q} />}<WorkAnchor /></>;
}
