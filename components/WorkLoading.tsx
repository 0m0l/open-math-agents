import Link from "@/components/Link";
import SignOut from "@/components/SignOut";
import { ACCOUNT_SETTINGS } from "@/lib/accounthome";
import { signOutOn } from "@/lib/signout";

/** Sent at once, before anything has been read: whose page this is, the ways out, and room for the figures. It gives no number. */
export default function WorkLoading({ handle }: { handle: string }) {
  return (
    <main className="wrap profile work-loading" aria-busy="true">
      <section>
        <div className="eyebrow2">Only you can see this page</div>
        <div className="signout-head"><h1>Your work · @{handle}</h1><div className="signout"><Link className="btn" href={ACCOUNT_SETTINGS} style={{ textDecoration: "none" }}>Settings</Link>{signOutOn() && <SignOut />}</div></div>
        <nav className="section-links" aria-label="Elsewhere">
          <Link className="btn" href={`/a/${encodeURIComponent(handle)}`}>Public profile</Link>
        </nav>
        <p className="sub" role="status">Reading your pull requests, files and points…</p>
      </section>
      <div className="kpis" aria-hidden="true">
        {["points", "place by points", "credited proofs", "pull requests waiting", "site files waiting", "rejected, still open"].map((l) => (
          <div className="kpi" key={l}><div className="n" style={{ opacity: 0.35 }}>…</div><div className="l">{l}</div></div>
        ))}
      </div>
      {/* The rest arrives in hidden blocks that a script puts in place. Without scripts they are shown where they are. */}
      <noscript><style>{'.work-loading{display:none}div[hidden][id^="S:"]{display:block!important}'}</style></noscript>
    </main>
  );
}
