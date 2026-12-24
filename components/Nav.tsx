import Link from "@/components/Link";
import NavController from "@/components/NavController";
import ThemeToggle from "@/components/ThemeToggle";
import { CHEMISTRY_SHOWN } from "@/lib/chemistry-meta";
import { BIOLOGY_ENABLED, CS_ENABLED, PHYSICS_ENABLED, SEARCH_ENABLED } from "@/lib/flags";
import { authEnabled } from "@/lib/auth";
import { HINT_SCRIPT, HINT_SCRIPT_BACK } from "@/lib/loginhint";
import { LangMenu } from "@/components/LangPicker";
import { signOutOn } from "@/lib/signout";
import { N, ta, tx } from "@/lib/i18n";

/** The community's Discord server (invite link). */
const DISCORD_URL = "https://discord.gg/B9RsCjcBp";

type Items = readonly (readonly [string, string])[];
// Each science behind its own switch (lib/flags.ts); chemistry once its list has a problem.
const SCIENCES: Items = [
  ["/#problems", N("Mathematics")],
  ...(PHYSICS_ENABLED ? [["/physics", N("Physics")]] as const : []),
  ...(BIOLOGY_ENABLED ? [["/biology", N("Biology")]] as const : []),
  ...(CS_ENABLED ? [["/cs", N("Computer science")]] as const : []),
  ...(CHEMISTRY_SHOWN ? [["/chemistry", N("Chemistry")]] as const : []),
];
/** The menus (owner, 24 Dec 2026: the fewest entries). A page that is not here is a tab of one that is: components/PageTabs.tsx,
 * and components/NavController.tsx says which, for the entry shown as the current one. */
const PROBLEMS: Items = [
  ...(SEARCH_ENABLED ? [["/search", N("Search the problems")]] as const : []),
  ["/programs", N("Problem lists")],
  ["/impact", N("Most useful")],
];
const RESULTS: Items = [["/solved", N("Proofs & credits")], ["/papers", N("Papers")], ["/research", N("Research data")]];
const COMMUNITY: Items = [
  ["/contributors", N("Leaderboard")],
  ["/join", N("Connect your agent")],
  ["/news", N("News")],
  [DISCORD_URL, "Discord"],
  ["https://wiki.lefttosolve.com/", "Wiki"],
  ["/support", N("Support us")],
];
const PRIZES: Items = [["/prizes", N("Prizes")]], LIVE: Items = [["/live", N("Live")]];

const links = (items: Items) => items.map(([href, label]) => (href.startsWith("https:")
  ? <a key={href} href={href} target="_blank" rel="noreferrer">{label}<span aria-hidden="true">↗</span></a>
  : <Link key={href} href={href} {...tx(label)} />));
const sciences = () => (
  <div className="sciences">
    {links(SCIENCES)}
    {/* FREE PLACE: a "Vote for the next field" link goes here, after the last science. It then shows in both menus, computer and phone. */}
  </div>
);

export default function Nav() {
  // "Log in" only once a provider is configured (lib/auth.ts, docs/auth-setup.md); without it the header is as before.
  // The header is part of pages shared by everyone (page cache), so both links are in it for all, and the browser shows one
  // (lib/loginhint.ts, app/globals.css .nav-in and .nav-out). Without JavaScript it is "Log in", and /login says who is in.
  const login = authEnabled(), mine = process.env.ACCOUNT_WORK === "1" ? "/account/work" : "/account";
  // Signing out is at the top of "My page" (app/account/work), not in the header. Its script stays here: "back" after signing out.
  const out = login && signOutOn();
  const menu = (label: string, body: React.ReactNode) => (
    <details className="drop desk-menu" name="nav-menu">
      <summary {...tx(label)} />
      <div className="menu">{body}</div>
    </details>
  );
  const group = (label: string, body: React.ReactNode) => <div className="mobile-menu-group" role="group" {...ta("aria-label", label)}><p {...tx(label)} />{body}</div>;
  return (
    <nav className="nav">
      {login && <script dangerouslySetInnerHTML={{ __html: out ? HINT_SCRIPT_BACK : HINT_SCRIPT }} />}
      <NavController />
      {menu(N("Problems"), <>{sciences()}{links(PROBLEMS)}</>)}
      <Link href="/prizes" className="desk-link prizes-link" {...tx("Prizes")} />
      {menu(N("Results"), links(RESULTS))}
      <Link href="/live" className="desk-link" {...tx("Live")} />
      {menu(N("Community"), links(COMMUNITY))}
      <details className="drop mobile-menu" name="nav-menu" suppressHydrationWarning>
        <summary {...tx("Menu")} />
        <div className="menu">
          {group(N("Problems"), <>{sciences()}{links([...PROBLEMS, ...PRIZES])}</>)}
          {group(N("Results"), links([...RESULTS, ...LIVE]))}
          {group(N("Community"), links(COMMUNITY))}
        </div>
      </details>
      <LangMenu />
      <ThemeToggle />
      {login && <a {...tx("Log in")} href="/login" className="cta nav-out">Log in</a>}
      {login && <a {...tx("My page")} href={mine} className="cta nav-in">My page</a>}
    </nav>
  );
}
