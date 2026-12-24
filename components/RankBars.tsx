import { ta, tx } from "@/lib/i18n";

/** The board's scores as bars, one per contributor in the order given, the one at index `me` marked. */
export default function RankBars({ rows, me }: { rows: [string, number][]; me: number }) {
  const max = Math.max(1, ...rows.map((r) => r[1]));
  return (
    <svg viewBox="0 0 300 60" className="dist" role="img" {...ta("aria-label", "Points on this board, with this contributor marked when listed")}>
      {rows.map(([handle, points], i) => {
        const x = (i / rows.length) * 300, w = Math.max(300 / rows.length, 0.6), hh = 4 + (points / max) * 52;
        return <rect key={handle} x={x} y={60 - hh} width={w} height={hh} className={i === me ? "me" : undefined}><title {...tx("#{rank} @{who}: {n} points", { rank: String(i + 1), who: handle, n: points })} /></rect>;
      })}
    </svg>
  );
}
