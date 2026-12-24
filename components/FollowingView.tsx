import Link from "@/components/Link";
import type { FollowingPage } from "@/lib/follownews";
import { ACCEPTED_LIST, byNews, FOLLOW_MAX, freshText, LATE_MS, type Followed } from "@/lib/followcore";

const n = (x: number) => x.toLocaleString("en-US");
const day = (iso: string) => new Date(iso).toLocaleDateString("en-GB", { day: "numeric", month: "short", year: "numeric", timeZone: "UTC" });
const time = (iso: string) => `${day(iso)}, ${new Date(iso).toISOString().slice(11, 16)} UTC`;

function Row({ f, name, unread }: { f: Followed; name: string; unread: boolean }) {
  const href = f.kind === "problem" ? `/p/${encodeURIComponent(f.shown)}` : `/a/${encodeURIComponent(f.shown)}`;
  return (
    <section className={f.freshTotal ? "panel follow-row fresh" : "panel follow-row"}>
      <header>
        <h3><Link href={href}>{name}</Link></h3>
        <form method="post" action="/api/account/follow">
          <input type="hidden" name="kind" value={f.kind} /><input type="hidden" name="id" value={f.shown} />
          <button type="submit" className="btn" name="do" value="stop" aria-label={`Stop following ${name}`}>Stop following</button>
        </form>
      </header>
      <p className="sub">{f.freshTotal ? <><span className="badge solved">New</span> {freshText(f.fresh)} · </> : null}followed since {day(f.at)}</p>
      {f.news.length ? (
        <ul className="feed">
          {f.news.map((x, i) => (
            <li key={`${x.href} ${x.at} ${i}`}>
              <time dateTime={x.at} title={time(x.at)}>{x.sent ? "sent " : ""}{day(x.at).replace(/ \d{4}$/, "")}</time>
              <span>{x.fresh && <span className="badge solved">New</span>} <a href={x.href}>{x.text}</a>{x.by && <> · by <Link href={`/a/${encodeURIComponent(x.by)}`}>@{x.by}</Link></>}</span>
            </li>
          ))}
        </ul>
      ) : <p className="follow-none">{unread ? "Nothing in what could be read this time." : f.kind === "problem" ? "No proof, reduction or submission shown yet." : "No accepted result shown yet."}</p>}
      {f.more > 0 && <p className="sub follow-more">{n(f.more)} more: <Link href={href}>{f.kind === "problem" ? "see the problem" : "see the profile"}</Link></p>}
    </section>
  );
}

/** What a signed-in person follows, with what is new for each (app/account/following). */
export default function FollowingView({ page, title, message }: { page: FollowingPage | null; title: (id: string) => string; message: string | null }) {
  const rows = [...(page?.rows ?? [])].sort(byNews), fresh = rows.filter((r) => r.freshTotal > 0).length;
  const groups = [["Problems", rows.filter((r) => r.kind === "problem")], ["People", rows.filter((r) => r.kind === "person")]] as const;
  return (
    <main className="wrap prose following" style={{ maxWidth: 820 }}>
      <div className="eyebrow2">Only you can see this page</div>
      <h1>Following</h1>
      <nav className="section-links" aria-label="Your pages"><a className="btn" href="/account">Account</a></nav>
      {message && <p className="callout" role="alert">{message}</p>}
      {!page ? <p className="callout" role="status">Your list cannot be read just now. Nothing is lost: try again in a few minutes.</p> : !rows.length ? (
        <div className="panel">
          <p>You do not follow anything yet.</p>
          <p>Press <b>Follow</b> on a problem or on a contributor&apos;s profile. This page then shows what is new since your last visit: proofs received or accepted, reductions, and the accepted results of the people you follow. Refusals are listed too, but not always marked new.</p>
          <p><Link href="/#problems" className="btn primary">Find a problem</Link> <Link href="/contributors" className="btn">Find a contributor</Link></p>
        </div>
      ) : <>
        <p>
          {fresh ? <><b>{n(fresh)} of the {n(rows.length)}</b> you follow {fresh === 1 ? "has" : "have"} something new</>
            : page.missing.length ? <>We could not check everything for the {n(rows.length)} you follow</>
            : <>Nothing new for the {n(rows.length)} you follow</>}{" "}
          {page.since ? <>since {time(new Date(Date.parse(page.since) - LATE_MS).toISOString())}.</> : "since you followed them."}
        </p>
        {page.missing.length > 0 && <p className="callout" role="status">Not read this time: {page.missing.join(", ")}. What is new there will still be marked at your next visit.</p>}
        {groups.map(([label, list]) => list.length > 0 && (
          <section key={label}>
            <h2>{label} · {n(list.length)}</h2>
            {list.map((f) => <Row key={`${f.kind} ${f.target}`} f={f} unread={page.missing.length > 0 && (f.kind === "problem" || page.missing.includes(ACCEPTED_LIST))} name={f.kind === "problem" ? title(f.target) : `@${f.shown}`} />)}
          </section>
        ))}
        <p className="sub" style={{ marginTop: 20 }}>
          What is marked new is counted from two and a half hours before the end of your last visit, because a result can take that long to be listed; pages opened less than 30 minutes apart are one visit.
          A refused pull request shows the day it was sent. One sent before your last visit may not be marked new when it is refused, because the list does not say when that happened.
          Of the files sent through the site, only the latest 5 proofs and 5 statements of each problem are read. For the physics, biology, computer science and chemistry problems settled without Lean, accepted results are listed, not what was sent. You can follow up to {n(FOLLOW_MAX)}. Nobody else sees what you follow, and no page counts who follows whom.
        </p>
      </>}
    </main>
  );
}
