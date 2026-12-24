import Link from "@/components/Link";
import { N, ta, tx } from "@/lib/i18n";
import { logoSize } from "@/lib/logosize";

/** tier sets the logo size: the bigger the contribution, the bigger the logo. */
export type BandSponsor = { name: string; url?: string; logo: string; tier: "backer" | "supporter" | "sponsor" | "lead"; showName?: boolean; small?: boolean; referrer?: boolean;
  /** an unofficial listing: shown after the others, and counted in its tier (owner, 6 Dec) */
  last?: boolean };

const TIERS = [
  { id: "lead", one: N("Made possible by {n} lead sponsor"), many: N("Made possible by {n} lead sponsors") },
  { id: "sponsor", one: N("Made possible by {n} sponsor"), many: N("Made possible by {n} sponsors") },
  { id: "supporter", one: N("Made possible by {n} supporter"), many: N("Made possible by {n} supporters") },
  { id: "backer", one: N("Made possible by {n} backer"), many: N("Made possible by {n} backers") },
] as const;

/**
 * "Made possible by": every sponsor's logo at once, standing still (owner, 5 Dec: wall A replaces the scrolling band).
 * One block per tier, highest first, each headed "Made possible by N <tier>": Supporters and above share one row of equal
 * cells (it wraps once they no longer fit), Backers fill the rows under it, smaller.
 */
export default function SponsorBand({ sponsors, slot }: { sponsors: BandSponsor[]; slot: ReturnType<typeof tx> }) {
  const blocks = TIERS.map((t) => ({ ...t, list: sponsors.filter((s) => s.tier === t.id) })).filter((b) => b.list.length);

  const logo = (s: BandSponsor, withName: boolean) => {
    const inner = (
      <>
        {/* eslint-disable-next-line @next/next/no-img-element */}
        <img src={s.logo} alt={withName && s.showName ? "" : s.name} {...logoSize(s.logo)} />
        {withName && s.showName ? <span className="sname">{s.name}</span> : null}
      </>
    );
    return s.url
      ? <a key={s.name} href={s.url} target="_blank" rel={s.referrer ? "sponsored" : "noreferrer sponsored"} title={s.name}>{inner}</a>
      : <span key={s.name} title={s.name}>{inner}</span>;
  };

  return (
    <section className="backed" {...ta("aria-label", "Sponsors")}>
      <div className="wrap backed-in">
        {blocks.map((b, i) => {
          const n = b.list.length;
          const big = b.id !== "backer";
          return (
            <div key={b.id} className={`wall-block${i ? " later" : ""}`}>
              <div className="wall-head">
                <span className="k" {...tx(n === 1 ? b.one : b.many, { n })} />
                {i === 0 ? <Link href="/sponsors#tiers" className="slot" {...slot} /> : null}
              </div>
              {big
                ? <div className={`wall-big t-${b.id}`}>{b.list.map((s) => <div key={s.name} className="cell">{logo(s, false)}</div>)}</div>
                : <div className="wall-small">{b.list.map((s) => logo(s, true))}</div>}
            </div>
          );
        })}
      </div>
    </section>
  );
}
