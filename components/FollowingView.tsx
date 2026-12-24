import Link from "@/components/Link";
import { dayT, fit, N, num, ta, tr, tx } from "@/lib/i18n";
import type { FollowingPage } from "@/lib/follownews";
import { ACCEPTED_LIST, byNews, FOLLOW_MAX, freshText, LATE_MS, type Followed } from "@/lib/followcore";

const day = (iso: string) => new Date(iso).toLocaleDateString("en-GB", { day: "numeric", month: "short", year: "numeric", timeZone: "UTC" });
const time = (iso: string) => `${day(iso)}, ${new Date(iso).toISOString().slice(11, 16)} UTC`;

/** What lib/follownews.ts and lib/followcore.ts write; a news line keeps the problem's title after it. */
const NEWS = [N("Proof accepted"), N("Disproof accepted"), N("Proof received"), N("Proof refused"), N("Proof received and merged"), N("Statement received"), N("Statement refused"), N("Statement received and merged"), N("Reduction received"), N("Reduction refused"), N("Reduction received and merged"),
  N("Step received"), N("Step refused"), N("Step received and merged"), N("Result accepted"), N("Result accepted ({wordout})"), N("proved"), N("disproved"), N("certified"), N("reproduced"), N("reviewed"), N("Reduced to {n} smaller step"), N("Reduced to {n} smaller steps"), N("Proof accepted: {title}"), N("Disproof accepted: {title}")];
const FRESH = [N("{n} accepted"), N("{n} received"), N("{n} refused"), N("{n} reduction"), N("{n} reductions")];
const MISSING = [N("accepted results"), N("open pull requests"), N("reductions"), N("files sent through the site")];
const SAID = [N("Log in to follow."), N("There is no such problem or person here."), N("This could not be saved just now. Try again in a few minutes.")];

function Row({ f, name, unread, id }: { f: Followed; name: string; unread: boolean; id: string }) {
  const href = f.kind === "problem" ? `/p/${encodeURIComponent(f.shown)}` : `/a/${encodeURIComponent(f.shown)}`;
  return (
    <section id={id} className={f.freshTotal ? "panel follow-row fresh" : "panel follow-row"}>
      <header>
        <h3><Link href={href}>{name}</Link></h3>
        {/* (the browser keeps the part after "#" when it is sent back: to the row that takes this one's place, not to the top of a long list) */}
        <form method="post" action={`/api/account/follow#${id}`}>
          <input type="hidden" name="kind" value={f.kind} /><input type="hidden" name="id" value={f.shown} />
          <button type="submit" className="btn" name="do" value="stop" {...ta("aria-label", "Stop following {name}", { name })} {...tx("Stop following")} />
        </form>
      </header>
      <p className="sub">{f.freshTotal ? <><span className="badge solved" {...tx("New")} /> {freshText(f.fresh).split(", ").map((x, i) => <span key={x}>{i > 0 && ", "}<span {...fit(x, FRESH)} /></span>)} · </> : null}<span {...tx("followed since {day}", { day: f.at.slice(0, 10) })} /></p>
      {f.news.length ? (
        <ul className="feed">
          {f.news.map((x, i) => (
            <li key={`${x.href} ${x.at} ${i}`}>
              <time dateTime={x.at} title={time(x.at)}>{x.sent && <><span {...tx("sent")} />{" "}</>}<span {...dayT(x.at)} /></time>
              <span>{x.fresh && <span className="badge solved" {...tx("New")} />} <a href={x.href} {...fit(x.text, NEWS)} />{x.by && <> · <Link href={`/a/${encodeURIComponent(x.by)}`}>@{x.by}</Link></>}</span>
            </li>
          ))}
        </ul>
      ) : <p className="follow-none" {...tx(unread ? "Nothing in what could be read this time." : f.kind === "problem" ? "No proof, reduction or submission shown yet." : "No accepted result shown yet.")} />}
      {f.more > 0 && <p className="sub follow-more"><span {...tx("{n} more:", { n: f.more })} /> <Link href={href} {...tx(f.kind === "problem" ? "see the problem" : "see the profile")} /></p>}
    </section>
  );
}

/** What a signed-in person follows, with what is new for each (app/account/following). */
export default function FollowingView({ page, title, message }: { page: FollowingPage | null; title: (id: string) => string; message: string | null }) {
  const rows = [...(page?.rows ?? [])].sort(byNews), fresh = rows.filter((r) => r.freshTotal > 0).length;
  const groups = [[N("Problems"), rows.filter((r) => r.kind === "problem")], [N("People"), rows.filter((r) => r.kind === "person")]] as const;
  const since = page?.since ? new Date(Date.parse(page.since) - LATE_MS).toISOString() : "";
  return (
    <main className="wrap prose following" style={{ maxWidth: 820 }}>
      <div className="eyebrow2" {...tx("Only you can see this page")} />
      <h1 {...tx("Following")} />
      <nav className="section-links" {...ta("aria-label", "Your pages")}><a className="btn" href="/account" {...tx("Account")} /></nav>
      {message && <p className="callout" role="alert" {...fit(message, SAID)} />}
      {!page ? <p className="callout" role="status" {...tx("Your list cannot be read just now. Nothing is lost: try again in a few minutes.")} /> : !rows.length ? (
        <div className="panel">
          <p {...tx("You do not follow anything yet.")} />
          <p {...tr("Press <b>Follow</b> on a problem or on a contributor's profile. This page then shows what is new since your last visit: proofs received or accepted, reductions, and the accepted results of the people you follow. Refusals are listed too, but not always marked new.")} />
          <p><Link href="/#problems" className="btn primary" {...tx("Find a problem")} /> <Link href="/contributors" className="btn" {...tx("Find a contributor")} /></p>
        </div>
      ) : <>
        <p>
          <span {...(fresh ? tr("<b>{n} of {all}</b> with something new.", {}, { n: fresh, all: rows.length }) : tx(page.missing.length ? "We could not check everything." : "Nothing new."))} />{" "}
          <span {...(page.since ? tx("Counted since {day}, {time} UTC.", { day: since.slice(0, 10), time: since.slice(11, 16) }) : tx("Counted since you followed them."))} />
        </p>
        {page.missing.length > 0 && <p className="callout" role="status"><span {...tx("Not read this time:")} /> {page.missing.map((x, i) => <span key={x}>{i > 0 && ", "}<span {...fit(x, MISSING)} /></span>)}. <span {...tx("What is new there will still be marked at your next visit.")} /></p>}
        {groups.map(([label, list]) => list.length > 0 && (
          <section key={label}>
            <h2><span {...tx(label)} /> · <span {...num(list.length)} /></h2>
            {list.map((f, i) => <Row key={`${f.kind} ${f.target}`} f={f} id={`${f.kind}-${i + 1}`} unread={page.missing.length > 0 && (f.kind === "problem" || page.missing.includes(ACCEPTED_LIST))} name={f.kind === "problem" ? title(f.target) : `@${f.shown}`} />)}
          </section>
        ))}
        <p className="sub" style={{ marginTop: 20 }}>
          <span {...tx("What is marked new is counted from two and a half hours before the end of your last visit, because a result can take that long to be listed; pages opened less than 30 minutes apart are one visit.")} />{" "}
          <span {...tx("A refused pull request shows the day it was sent. One sent before your last visit may not be marked new when it is refused, because the list does not say when that happened.")} />{" "}
          <span {...tx("Of the files sent through the site, only the latest 5 proofs and 5 statements of each problem are read. For the physics, biology, computer science and chemistry problems settled without Lean, accepted results are listed, not what was sent.")} />{" "}
          <span {...tx("You can follow up to {n}. Nobody else sees what you follow, and no page counts who follows whom.", { n: FOLLOW_MAX })} />
        </p>
      </>}
    </main>
  );
}
