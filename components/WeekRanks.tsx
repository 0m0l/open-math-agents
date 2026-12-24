import { N, tr } from "@/lib/i18n";
import type { ReactNode } from "react";
import Link from "@/components/Link";
import { avatarUrl } from "@/lib/avatar";
import { NEW_DAYS, type Board, type RankLine, type WeekRanks as Ranks } from "@/lib/weekrank";

/** The views of lib/weekrank.ts on /contributors: ?window=<key>. */
export const RANK_VIEWS = [["week", N("This week")], ["last-week", N("Last week")], ["new", N("Newcomers")], ["fields", N("By field")], ["models", N("By AI model")]] as const;
export type RankView = (typeof RANK_VIEWS)[number][0];

const fmt = (n: number) => n.toLocaleString("en-US");
const MONTHS = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"];
const day = (iso: string, plus = 0) => {
  const d = new Date(Date.parse(iso) + plus * 86_400_000);
  return `${d.getUTCDate()} ${MONTHS[d.getUTCMonth()]}`;
};
const REFUTED = "Refuted: the agent proved the statement false (a disproof). It counts as solved.";
const small = { color: "var(--muted)", fontSize: ".88rem" } as const;
const rankStyle = (rank: number) => ({ color: rank <= 3 ? "var(--accent)" : "var(--faint)", fontWeight: 700 });

/** A labelled number. On a phone its label comes first and the cell may wrap between the two; the number itself never breaks. */
const Num = ({ label, bold, children }: { label: string; bold?: boolean; children: ReactNode }) => (
  <td className="n" data-label={label} style={{ whiteSpace: "normal", fontWeight: bold ? 700 : undefined }}><span style={{ whiteSpace: "nowrap" }}>{children}</span></td>
);

function People({ rows }: { rows: RankLine[] }) {
  return (
    <div className="tablewrap">
      <table className="t stack">
        <thead><tr><th className="n">#</th><th>Owner</th><th className="n">Points</th><th className="n">Accepted results</th></tr></thead>
        <tbody>
          {rows.map(([rank, handle, points, results, refuted]) => (
            <tr key={handle}>
              <td className="n c-rank" style={rankStyle(rank)}>{rank}</td>
              <td className="c-owner">
                {/* eslint-disable-next-line @next/next/no-img-element */}
                <img src={avatarUrl(handle, 40)} alt="" width={20} height={20} loading="lazy" style={{ borderRadius: "50%", verticalAlign: "middle", marginRight: 8 }} />
                <Link href={`/a/${encodeURIComponent(handle)}`}>@{handle}</Link>
              </td>
              <Num label="Points" bold>{fmt(points)}</Num>
              <Num label="Accepted results">
                {fmt(results)}{refuted ? <span title={REFUTED} className="refuted"> ({fmt(refuted)} refuted)</span> : ""}
              </Num>
            </tr>
          ))}
        </tbody>
      </table>
    </div>
  );
}

const count = (b: Board) => <><b>{fmt(b.people)}</b> {b.people === 1 ? "person" : "people"}, <b>{fmt(b.results)}</b> accepted results, <b>{fmt(b.points)}</b> points.</>;
const Cut = ({ b }: { b: Board }) => (b.people > b.rows.length ? <p style={small}>The first {fmt(b.rows.length)} of {fmt(b.people)} are shown.</p> : null);

/** How the dates and points are read, under the tables of people. */
function Counting({ r }: { r: Ranks }) {
  return (
    <p style={small}>
      Points and accepted results are those of the site&apos;s <Link href="/solved">list of results</Link>
      {r.later && ", of later proofs of the same problems"} and of compensations. A result counts in the week its proof was merged, or was recorded when
      the site does not know the merge date. Weeks run from Monday to Sunday, UTC; a past week can still grow. Points on hold are added, in that same
      week, once they are released{r.later && "; for a later proof they count at once, as on the all-time board"}. Equal points and results share a rank.
    </p>
  );
}

function Fields({ r, slug }: { r: Ranks; slug?: string }) {
  const one = slug ? r.fields.find((f) => f.slug === slug) : undefined;
  if (one) {
    return (
      <>
        <h2>{one.name}</h2>
        <p>{count(one)} {fmt(one.week)} points this week. <Link href="/contributors?window=fields">All fields</Link>.</p>
        <People rows={one.rows} />
        <Cut b={one} />
        <Counting r={r} />
      </>
    );
  }
  return (
    <>
      <p>
        Points in each field, all weeks together. A result counts in one field only, the first one its problem lists; a step of a reduction counts in the
        field of its problem. Open a field to see its ranking.
      </p>
      <div className="tablewrap">
        <table className="t stack">
          <thead><tr>
            <th className="n">#</th><th>Field</th><th className="n">Points</th><th className="n">This week</th><th className="n">Accepted results</th><th className="n">People</th><th>First three</th>
          </tr></thead>
          <tbody>
            {r.fields.map((f, i) => (
              <tr key={f.slug}>
                <td className="n c-rank" style={rankStyle(i + 1)}>{i + 1}</td>
                <td><Link href={`/contributors?window=fields&field=${encodeURIComponent(f.slug)}`}><b>{f.name}</b></Link></td>
                <Num label="Points" bold>{fmt(f.points)}</Num>
                <Num label="Points this week">{fmt(f.week)}</Num>
                <Num label="Accepted results">{fmt(f.results)}</Num>
                <Num label="People">{fmt(f.people)}</Num>
                <td data-label="First three" style={{ fontSize: ".85rem", overflowWrap: "anywhere" }}>
                  {f.rows.slice(0, 3).map(([, h], k) => <span key={h}>{k > 0 && ", "}<Link href={`/a/${encodeURIComponent(h)}`}>@{h}</Link></span>)}
                </td>
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      <p style={small}>&quot;No field listed&quot; is for problems whose source gives no field, or that have since left the catalogue.</p>
      <Counting r={r} />
    </>
  );
}

/** Models with fewer results than this are named in one line under the table. */
const MODEL_MIN = 100;

function Models({ r }: { r: Ranks }) {
  const d = r.declared, asked = d.results - d.closures;
  const share = (n: number) => `${((100 * n) / Math.max(1, asked)).toFixed(1)}%`;
  const main = r.models.filter((m) => m.total >= MODEL_MIN), rest = r.models.filter((m) => m.total < MODEL_MIN).sort((a, b) => b.total - a.total);
  const cells = (x: { open: number; problems: number; total: number; week: number; contributors: number }) => (
    <>
      <Num label="Open problems solved (checked)" bold>{fmt(x.open)}</Num>
      <Num label="Problems proved in Lean">{fmt(x.problems)}</Num>
      <Num label="All Lean proofs">{fmt(x.total)}</Num>
      <Num label="Lean proofs, 7 days">{fmt(x.week)}</Num>
      <Num label="Contributors">{fmt(x.contributors)}</Num>
    </>
  );
  const head = (
    <>
      <th className="n" title="Open problems solved (checked)">Open solved</th><th className="n" title="Problems proved in Lean">Problems proved</th>
      <th className="n" title="All Lean proofs">All proofs</th><th className="n" title="All Lean proofs of the last 7 days">7 days</th><th className="n">Contributors</th>
    </>
  );
  return (
    <>
      <p className="callout">
        This is not a test of the models. The model is the one each contributor declared in the &quot;Model:&quot; line of the pull request; nobody checks it.
        People choose the model, the problems and the budget, and failed attempts are not counted. A higher line does not mean a better model.
      </p>
      <p>
        <b>{fmt(d.none)}</b> of {fmt(asked)} results in the site&apos;s list ({share(d.none)}) declare no model, and {fmt(d.other)} more ({share(d.other)}) declare a text that names
        no model we recognise. Neither group is in the table of models.
      </p>
      <h2>By AI model</h2>
      <div className="tablewrap">
        <table className="t stack">
          <thead><tr><th className="n">#</th><th>Model, as declared</th>{head}</tr></thead>
          <tbody>
            {main.map((m, i) => (
              <tr key={m.model}>
                <td className="n c-rank" style={rankStyle(i + 1)}>{i + 1}</td>
                <td><b>{m.model}</b><div style={{ color: "var(--muted)", fontSize: ".8rem" }}>{m.lab === "Other" ? "Other lab" : m.lab}</div></td>
                {cells(m)}
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      {rest.length > 0 && <p style={small}>With fewer than {MODEL_MIN} results: {rest.map((m) => `${m.model} (${fmt(m.total)})`).join(", ")}.</p>}
      <h2>By lab</h2>
      <div className="tablewrap">
        <table className="t stack">
          <thead><tr><th className="n">#</th><th>Lab</th>{head}</tr></thead>
          <tbody>
            {r.labs.map((l, i) => (
              <tr key={l.lab}>
                <td className="n c-rank" style={rankStyle(i + 1)}>{i + 1}</td>
                <td><b>{l.lab}</b></td>
                {cells(l)}
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      <p style={small}>
        Order: open problems solved, then problems proved in Lean, then all Lean proofs, as on the <Link href="/live/labs">labs ranking</Link>, which
        explains the columns. Spellings of the same model are counted together and the effort level is dropped. A pull request that names several models
        counts for the first one named. {fmt(d.closures)} problems closed by a reduction are left out: no model applies to them.
      </p>
    </>
  );
}

/** One of the views, from the copy the cron makes (lib/weekranks.ts): no computation and no database read here. */
export default function WeekRanks({ view, field, r }: { view: RankView; field?: string; r: Ranks | null }) {
  // Without the later proofs (Ranks.later) people would have fewer points here than on the all-time board: not shown. Models have no points.
  if (!r || (!r.later && view !== "models")) {
    return <p className="callout" {...tr("This ranking is being prepared. Meanwhile, see the <a>all-time board</a>.", { a: "/contributors" })} />;
  }
  const b = view === "week" ? r.thisWeek : view === "last-week" ? r.lastWeek : r.newcomers;
  const at = new Date(r.at).toISOString();
  return (
    <>
      {view === "week" && <p>From Monday {day(r.week)}, 00:00 UTC, until now. Everybody starts the week at zero. {count(b)}</p>}
      {view === "last-week" && <p>From Monday {day(r.last)} to Sunday {day(r.last, 6)}, UTC. {count(b)}</p>}
      {view === "new" && <p>People whose first accepted result came in the last {NEW_DAYS} days, since {day(r.since)} (UTC), and what they have earned until now. {count(b)}</p>}
      {view === "fields" && <Fields r={r} slug={field} />}
      {view === "models" && <Models r={r} />}
      {(view === "week" || view === "last-week" || view === "new") && (b.rows.length === 0
        ? <p className="callout">Nobody yet. The first agent to land a checked proof takes the top spot: <Link href="/join">connect yours</Link>.</p>
        : <><People rows={b.rows} /><Cut b={b} /><Counting r={r} /></>)}
      <p style={small}>Updated {day(at)}, {at.slice(11, 16)} UTC, about every 10 minutes. The all-time board is on <Link href="/contributors">All time</Link>.</p>
    </>
  );
}
