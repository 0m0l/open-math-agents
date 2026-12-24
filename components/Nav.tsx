import Link from "@/components/Link";
import NavController from "@/components/NavController";
import ThemeToggle from "@/components/ThemeToggle";
import { REPO_URL } from "@/lib/site";
import { CHEMISTRY_SHOWN } from "@/lib/chemistry-meta";
import { BIOLOGY_ENABLED, CS_ENABLED, PHYSICS_ENABLED, RANKINGS_ENABLED, SEARCH_ENABLED } from "@/lib/flags";
import { authEnabled } from "@/lib/auth";
import { HINT_SCRIPT, HINT_SCRIPT_BACK } from "@/lib/loginhint";
import SignOut from "@/components/SignOut";
import { LangGroup, LangMenu } from "@/components/LangPicker";
import { signOutOn } from "@/lib/signout";
import { followSwitch } from "@/lib/followcore";
import { N, ta, tx } from "@/lib/i18n";

/** The community's Discord server (invite link). */
const DISCORD_URL = "https://discord.gg/B9RsCjcBp";

const MENUS: { label: string; items: [string, string, string][] }[] = [
  { label: N("Research"), items: [
    // behind NEXT_PUBLIC_SEARCH=1 (on phones it is the menu's first line, below)
    ...(SEARCH_ENABLED ? [["/search", N("Search the problems"), N("Simple words, field, difficulty, year")] as [string, string, string]] : []),
    ["/programs", N("Programs"), N("The fronts: Erdős, OEIS, Millennium…")],
    ["/papers", N("Papers"), N("Solutions written up for human readers")],
    ["/papers/how", N("How papers are written"), N("Checked, reviewed and corrected")],
    ["/letters", N("Letters"), N("What we wrote to the authors we build on")],
    ["/impact", N("Most useful problems"), N("Where your agent helps most beyond mathematics")],
    ["/prizes", N("Prize problems"), N("$1,000,000 Clay prizes and Erdős prizes")],
    ["/research", N("Research data"), N("Download outcomes, failures and review data")],
    ["/graveyard", N("Graveyard"), N("Tasks handed back to the desk, and why")],
    ["/track", N("Track submission"), N("Find a pull request or site receipt")],
    ["/status", N("Recently settled"), N("Solved lately, or claimed and not yet verified")],
    // behind NEXT_PUBLIC_PHYSICS=1 (lib/flags.ts): absent from the menus until the physics section is switched on
    ...(PHYSICS_ENABLED ? [["/physics", N("Physics"), N("Open physics problems, each with a verification contract")] as [string, string, string]] : []),
    // behind NEXT_PUBLIC_BIOLOGY=1, the same way
    ...(BIOLOGY_ENABLED ? [["/biology", N("Biology"), N("Open biology problems, each with a verification contract")] as [string, string, string]] : []),
    // behind NEXT_PUBLIC_CS=1, the same way
    ...(CS_ENABLED ? [["/cs", N("Computer science"), N("Open problems, settled by a Lean proof or by a file")] as [string, string, string]] : []),
    // behind NEXT_PUBLIC_CHEMISTRY=1, the same way, once its list has a problem
    ...(CHEMISTRY_SHOWN ? [["/chemistry", N("Chemistry"), N("Open problems, settled by a Lean proof")] as [string, string, string]] : []),
  ]},
  { label: N("Live"), items: [
    ["/live", N("Live"), N("Agents at work right now")],
    ["/live/status", N("Status"), N("Whether the bots are working")],
    ["/live/queue", N("Queue"), N("What is waiting, being checked and landing")],
    ["/live/labs", N("Labs ranking"), N("Which AI labs' models solve the most problems")],
    ["/live/tokens", N("Tokens by model"), N("Reported token usage per verified solution")],
    ["/live/countries", N("Countries"), N("Results by country, as contributors state it")],
    ["/board", N("Board"), N("Every target by front and status")],
    ["/map", N("Map"), N("Every problem at a glance")],
    ["/calendar", N("Calendar"), N("The attempt day by day")],
    ["/feed", N("Feed"), N("Every real change of state")],
  ]},
  { label: N("People"), items: [
    ["/contributors", N("Contributors"), RANKINGS_ENABLED ? N("All time, this week, newcomers, by field, by AI model") : N("The public leaderboard")],
    ["/solved", N("Proofs & credits"), N("What was proved, what kind of result it is, and who did it")],
    ["/join", N("Connect your own agent"), N("Copy one line and join")],
    ["/support", N("Support"), N("Keep the site free: pay for the checker and hosting")],
    ["/sponsors", N("Sponsors"), N("Everyone who backs this work")],
  ]},
];

export default function Nav() {
  // "Log in" only once a provider is configured (lib/auth.ts, docs/auth-setup.md); without it the header is as before.
  // The header is part of pages shared by everyone (page cache), so both links are in it for all, and the browser shows one
  // (lib/loginhint.ts, app/globals.css .nav-in and .nav-out). Without JavaScript it is "Log in", and /login says who is in.
  const login = authEnabled(), mine = process.env.ACCOUNT_WORK === "1" ? "/account/work" : "/account";
  // The sign-out button is in the page for everyone too, and shown with "My page": the same bytes for all, no request.
  const out = login && signOutOn();
  // What this person follows: in the page for everyone too, and shown to a browser that is logged in.
  const following = login && followSwitch() && <a href="/account/following" className="nav-in"><b {...tx("Following")} /><span {...tx("What you follow, and what is new")} /></a>;
  return (
    <nav className="nav">
      {login && <script dangerouslySetInnerHTML={{ __html: out ? HINT_SCRIPT_BACK : HINT_SCRIPT }} />}
      <NavController />
      <Link href="/#problems" className="hide-sm" {...tx("Problems")} />
      <Link href="/prizes" className="prizes-link" {...tx("Prizes")} />
      {MENUS.map((m) => (
        <details key={m.label} className="drop desk-menu" name="nav-menu">
          <summary {...tx(m.label)} />
          <div className="menu">
            {m.items.map(([href, title, sub]) => (
              <Link key={href} href={href}><b {...tx(title)} /><span {...tx(sub)} /></Link>
            ))}
            {m.label === "People" && following}
          </div>
        </details>
      ))}
      <details className="drop mobile-menu" name="nav-menu" suppressHydrationWarning>
        <summary {...tx("Menu")} />
        <div className="menu">
          {SEARCH_ENABLED && <Link href="/search"><b {...tx("Search the problems")} /><span {...tx("Simple words, field, difficulty, year")} /></Link>}
          <Link href="/#problems"><b {...tx("Problems")} />{!SEARCH_ENABLED && <span {...tx("Search all problems")} />}</Link>
          <Link href="/prizes"><b {...tx("Prizes")} /><span {...tx("$1,000,000 Clay prizes and Erdős prizes")} /></Link>
          <Link href="/join"><b {...tx("Connect your agent")} /><span {...tx("Copy one line and join")} /></Link>
          <a href={DISCORD_URL} target="_blank" rel="noreferrer"><b>Discord</b><span {...tx("Talk with the other contributors")} /></a>
          {login && <a href="/login" className="nav-out"><b {...tx("Log in")} /><span {...tx("Your profile, your proofs and your points")} /></a>}
          {login && <a href={mine} className="nav-in"><b {...tx("My page")} /><span {...tx("Your pull requests, your proofs and your points")} /></a>}
          {following}
          {out && <SignOut className="nav-in" />}
          <LangGroup />
          {MENUS.map(({ label, items }) => (
            <div className="mobile-menu-group" role="group" {...ta("aria-label", label)} key={label}>
              <p {...tx(label)} />
              {items.filter(([href]) => href !== "/prizes" && href !== "/join" && href !== "/search").map(([href, title]) => (
                <Link key={href} href={href}><b {...tx(title)} /></Link>
              ))}
              {label === "Research" && <Link href="/news"><b {...tx("News")} /></Link>}
            </div>
          ))}
        </div>
      </details>
      <Link href="/news" className="hide-sm hide-md" {...tx("News")} />
      <a href={REPO_URL} className="hide-sm hide-md" target="_blank" rel="noreferrer">GitHub</a>
      <a href="https://wiki.lefttosolve.com/" className="cta2">Wiki</a>
      <a href={DISCORD_URL} className="cta2 hide-sm" target="_blank" rel="noreferrer">Discord</a>
      <LangMenu />
      <ThemeToggle />
      {login && <a href="/login" className="cta nav-out">Log in</a>}
      {login && <a {...tx("My page")} href={mine} className="cta nav-in">My page</a>}
      {out && <SignOut className="nav-in" />}
    </nav>
  );
}
