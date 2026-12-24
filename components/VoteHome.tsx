import type { ReactNode } from "react";
import VoteHomeCards from "@/components/VoteHomeCards";
import { VOTE_ENABLED } from "@/lib/flags";
import { tx } from "@/lib/i18n";
import { votingOpen } from "@/lib/vote";
import { VOTE_IDS } from "@/lib/votefields";
import { threeOfHour } from "@/lib/votehome";

/**
 * "Which field comes next?" on the home page, before `next` (the leaderboard). Switched off, it gives back `next` itself: the page is then
 * byte for byte what it was. Rendered for everybody alike, without any call: the three fields of the hour, as links to /vote, are what a
 * reader without scripts keeps. The rest is components/VoteHomeCards.tsx. The styles are here, not in a stylesheet every page would load.
 */
export const votesBefore = (next: ReactNode): ReactNode => (VOTE_ENABLED ? <><VoteHome />{next}</> : next);

function VoteHome() {
  return (
    <section className="block wrap vh" id="next-field" aria-labelledby="vh-title">
      <style dangerouslySetInnerHTML={{ __html: CSS }} />
      <div className="h2"><h2 id="vh-title" {...tx("Which field comes next?")} /><a href="/vote" {...tx("See all {n} →", { n: VOTE_IDS.length })} /></div>
      <VoteHomeCards first={threeOfHour(Math.floor(Date.now() / 3_600_000))} open={votingOpen()} all={VOTE_IDS.length} />
    </section>
  );
}

const CSS = `
.vh{scroll-margin-top:70px}.vh .h2 a{color:var(--muted)}
.vh ul{list-style:none;margin:0;padding:0;display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:16px}
.vh li{display:grid;grid-template-columns:minmax(0,1fr) auto;grid-template-rows:auto 1fr auto;gap:6px 20px;align-items:center;margin:0;border:1px solid var(--line-2);border-radius:var(--radius);padding:20px 22px}
.vh li.on{background:var(--accent-tint);border-color:var(--accent-line)}.vh li.on .vh-bar{background:var(--accent-line)}
.vh h3{margin:0;font-size:1.12rem;font-weight:600;grid-column:1/-1}
.vh li p{margin:0 0 10px;min-height:2.9em;align-self:start;color:var(--muted);font-size:.93rem;line-height:1.45;grid-column:1/-1}
.vh-m{display:grid;gap:10px;align-content:center;min-height:42px}
.vh-bar{display:block;height:8px;border-radius:4px;background:var(--line);overflow:hidden}.vh-bar i{display:block;height:100%;border-radius:4px;background:var(--accent-bg)}
.vh-p{font-family:var(--serif);font-weight:500;font-size:1.5rem;line-height:1;font-variant-numeric:tabular-nums}
.vh-few{color:var(--muted);font-size:.93rem;font-variant-numeric:tabular-nums}
.vh-btn{display:inline-flex;align-items:center;justify-content:center;gap:6px;min-height:44px;min-width:104px;padding:0 20px;box-sizing:border-box;border:1.5px solid var(--accent);border-radius:999px;background:var(--bg);color:var(--accent);font:650 .95rem var(--sans);text-decoration:none;white-space:nowrap;cursor:pointer}
.vh-btn:hover{background:var(--accent-tint)}
.vh-btn[aria-pressed="true"]{background:var(--accent-bg);color:var(--accent-ink)}.vh-btn[aria-pressed="true"]:hover{background:var(--accent-bg-hover)}
.vh-btn[aria-disabled="true"]{opacity:.6}
.vh-n{margin:14px 0 0;min-height:1.5em;color:var(--faint);font-size:.88rem}.vh-n [role="alert"]{color:var(--warn)}
.vh-n a{display:none;color:var(--accent);font-weight:650;text-decoration:none;white-space:nowrap}.vh-n a.show{display:inline}
@media (max-width:1000px) and (min-width:761px){.vh li{padding:18px 16px;gap:6px 12px}.vh li p{min-height:4.35em}.vh-btn{min-width:88px;padding:0 14px}}
@media (max-width:760px){
.block.vh{padding-bottom:20px}.vh .h2{margin-bottom:12px}.vh .h2 a{display:none}.vh-n a{display:inline}
.vh ul{grid-template-columns:minmax(0,1fr);gap:0;border:1px solid var(--line-2);border-radius:var(--radius);overflow:hidden}
.vh li{border:0;border-top:1px solid var(--line);border-radius:0;padding:12px 16px;gap:4px 20px}.vh li:first-child{border-top:0}
.vh li p{margin-bottom:4px;font-size:.9rem}
.vh-m{grid-template-columns:minmax(0,1fr) auto;align-items:center;gap:12px}.vh-p{font-size:1.3rem}.vh-n{margin-top:12px;min-height:4.5em}
}`;
