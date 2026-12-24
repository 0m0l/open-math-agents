import { dayT, num as count, ta, tx } from "@/lib/i18n";
import type { Hour } from "@/lib/opsstatus";

/** The hourly charts and the split bars of /live/queue: plain SVG and HTML, drawn on the server. */
const W = 460, H = 150, L = 44, B = 20;
const num = (n: number) => n.toLocaleString("en-US");
const label = (t: number) => `${new Date(t).toLocaleString("en-GB", { day: "numeric", month: "short", timeZone: "UTC" })} ${new Date(t).toISOString().slice(11, 16)}`;

/** A round top for the axis: 1, 2 or 5 times a power of ten, in two steps. */
export function axisTop(max: number): number {
  if (max <= 0) return 2;
  const p = 10 ** Math.floor(Math.log10(max));
  const m = [1, 2, 4, 5, 10].find((k) => k * p >= max) ?? 10;
  return Math.max(2, m * p);
}

export function HourChart({ title, hours, pick, tone, line, shade }: {
  title: string; hours: Hour[]; pick: (h: Hour) => number | null; tone: "pr" | "site"; line?: boolean; shade?: (h: Hour) => boolean;
}) {
  const v = hours.map(pick), known = v.filter((x): x is number => x !== null);
  if (known.length < 2) return null; // (nothing recorded yet: a chart would show a shape that is not there)
  const top = axisTop(Math.max(...known)), bw = (W - L) / v.length;
  const y = (n: number) => 8 + H * (1 - n / top), x = (i: number) => L + i * bw;
  // (an hour with no reading breaks the line: nothing is drawn across it)
  let d = "";
  v.forEach((n, i) => { if (n !== null) d += `${i === 0 || v[i - 1] === null ? "M" : "L"}${(x(i) + bw / 2).toFixed(1)} ${y(n).toFixed(1)}`; });
  return (
    <figure className="q-chart">
      <figcaption {...tx(title)} />
      <svg viewBox={`0 0 ${W} ${H + B + 8}`} role="img" {...ta("aria-label", "{word}: latest {n1}, highest {n2} in the last 48 hours", { word: title, n1: known.at(-1)!, n2: Math.max(...known) })}>
        {shade && hours.map((h, i) => shade(h) && <rect key={i} x={x(i)} y={8} width={bw} height={H} className="q-shade" />)}
        {[0, top / 2, top].map((g) => (
          <g key={g}><line x1={L} x2={W} y1={y(g)} y2={y(g)} className="q-grid" /><text x={L - 6} y={y(g) + 4} textAnchor="end">{num(g)}</text></g>
        ))}
        {line ? <path d={d} className={`q-line ${tone}`} /> : v.map((n, i) => n ? <rect key={i} x={x(i) + 0.75} y={y(n)} width={bw - 1.5} height={8 + H - y(n)} rx={1.5} className={`q-bar ${tone}`} /> : null)}
        {hours.map((h, i) => (
          <g key={h.at}>
            <rect x={x(i)} y={8} width={bw} height={H} className="q-hit"><title>{`${label(h.at)} UTC: ${v[i] === null ? "not recorded" : num(v[i]!)}`}</title></rect>
            {i % 12 === 0 && <text x={x(i)} y={H + B + 4}><tspan {...dayT(h.at)} />{` ${new Date(h.at).toISOString().slice(11, 16)}`}</text>}
          </g>
        ))}
      </svg>
    </figure>
  );
}

export type Part = { label: string; n: number; tone: "done" | "work" | "wait" | "late" | "stop" | "off" };
/** One bar split into its parts, with every part named and counted underneath. */
export function SplitBar({ title, parts }: { title: string; parts: Part[] }) {
  const total = parts.reduce((s, p) => s + p.n, 0);
  if (!total) return null;
  return (
    <div className="q-split">
      <h3 {...tx(title)} />
      <div className="q-splitbar" aria-hidden="true">{parts.map((p) => p.n > 0 && <i key={p.label} className={p.tone} style={{ flexGrow: p.n }} />)}</div>
      <ul>{parts.map((p) => <li key={p.label}><i className={p.tone} aria-hidden="true" /><b {...count(p.n)} /> <span {...tx(p.label)} /></li>)}</ul>
    </div>
  );
}
