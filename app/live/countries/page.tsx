import LiveTabs from "@/components/LiveTabs";
import { getCountryRanking } from "@/lib/rankings";
import { MIN_GROUP } from "@/lib/rankcore";
import { REPO_URL } from "@/lib/site";
import { ago } from "@/lib/time";
import { both, fit, N, num, own, ta, tr, trs, tx } from "@/lib/i18n";

export const revalidate = 600;
export const metadata = {
  title: "Countries",
  description: "Problems solved on Left to Solve by country: the country each contributor declared, else the one in their public GitHub profile's location (self-declared, not verified).",
};

const shown = (hidden: boolean | undefined, n: number) => (hidden ? { children: "–" } : num(n));
/** The names of the two groups (lib/rankcore.ts countryRankingOf), so that they have a translation. */
const GROUPS = [N("Other countries"), N("Not stated"), N("Not stated or other countries")];
const updated = (t: string) => fit(`Updated ${t}.`, [N("Updated just now."), N("Updated {n} min ago."), N("Updated {n} h ago."), N("Updated {n} d ago.")]);

export default async function LiveCountries() {
  const r = await getCountryRanking().catch(() => null);
  const rows = r?.rows ?? [];
  const max = Math.max(1, ...rows.map((x) => x.open));
  return (
    <main className="wrap prose labs" style={{ maxWidth: 1080 }}>
      <h1 {...tx("Countries")} />
      <LiveTabs at="/live/countries" />
      <p className="callout" {...tr("GitHub has no nationality field. Each contributor counts under the country they <b1>declared</b1> (signed with their GitHub SSH key, see below); otherwise under the country read from the free-text \"location\" field of their public GitHub profile (a country, a town of 15,000 people or more, or a region). A location we cannot place, or none at all, counts as <b2>Not stated</b2>. Self-declared; not verified.")} />
      <p {...tr("Each proof counts for the contributor credited with it. Countries are ranked by <b1>open problems solved</b1> (statement checked against the original problem), then by problems proved in Lean, then by all Lean proofs. Only totals are shown, and never for fewer than {min} people: countries with fewer than {min} contributors are counted together under <b2>Other countries</b2> (without naming them), and that group joins <b3>Not stated</b3> when it is itself under {min}.", {}, { min: MIN_GROUP })} />
      {r && <p className="updated" {...updated(ago(new Date(r.at).toISOString()))} />}
      {!r ? <p className="callout" {...tx("The ranking cannot be shown just now. It is counted again every few minutes.")} /> : rows.length === 0 && !r?.other && !r?.notStated ? <p className="callout" {...tx("No contributor's country is known yet: profiles are read a few at a time, so this fills in over the next hours.")} /> : (
        <div className="tablewrap">
          <table className="t stack">
            <thead>
              <tr>
                <th className="n">#</th><th {...tx("Country")} /><th {...tx("Open problems solved (checked)")} /><th className="n" {...tx("Problems proved in Lean")} />
                <th className="n" {...tx("All Lean proofs")} /><th className="n" {...tx("Contributors")} />
              </tr>
            </thead>
            <tbody>
              {rows.map((x, i) => (
                <tr key={x.code}>
                  <td className="n c-rank" style={{ fontWeight: 700, color: i < 3 ? "var(--accent)" : "var(--faint)" }}>{i + 1}</td>
                  <td><b {...(x.code ? { ...tx("{country}", { country: x.code }), children: x.name } : { children: x.name })} /></td>
                  <td {...ta("data-label", "Open problems solved (checked)")}>
                    <div style={{ display: "flex", alignItems: "center", gap: 8 }}>
                      <span style={{ fontWeight: 700, minWidth: 44, textAlign: "right" }} {...num(x.open)} />
                      <span aria-hidden="true" style={{ display: "inline-block", height: 10, borderRadius: 5, background: "var(--accent)", width: `${Math.max(2, (x.open / max) * 90)}px` }} />
                    </div>
                  </td>
                  <td className="n" {...both(ta("data-label", "Problems proved in Lean"), num(x.problems))} />
                  <td className="n" {...both(ta("data-label", "All Lean proofs"), num(x.total))} />
                  <td className="n" {...both(ta("data-label", "Contributors"), num(x.contributors))} />
                </tr>
              ))}
              {[r?.other, r?.notStated].map((g) => g && (
                <tr key={g.code ?? "none"} style={{ color: "var(--muted)" }}>
                  <td className="n c-rank">–</td>
                  <td>
                    <b {...fit(g.name, GROUPS)} />
                    {r?.other === g && <div style={{ fontSize: ".8rem" }} {...tx("{n} countries with fewer than {min} contributors each", { n: r.other.countries, min: MIN_GROUP })} />}
                    {g.hidden && <div style={{ fontSize: ".8rem" }} {...tx("Fewer than {min} contributors: numbers not shown", { min: MIN_GROUP })} />}
                  </td>
                  <td {...ta("data-label", "Open problems solved (checked)")}>
                    <div style={{ display: "flex", alignItems: "center", gap: 8 }}><span style={{ minWidth: 44, textAlign: "right" }} {...shown(g.hidden, g.open)} /></div>
                  </td>
                  <td className="n" {...both(ta("data-label", "Problems proved in Lean"), shown(g.hidden, g.problems))} />
                  <td className="n" {...both(ta("data-label", "All Lean proofs"), shown(g.hidden, g.total))} />
                  <td className="n" {...both(ta("data-label", "Contributors"), shown(g.hidden, g.contributors))} />
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      )}
      <p style={{ color: "var(--muted)", fontSize: ".88rem" }} {...trs([
        r && r.unknownYet > 0 ? ["{n} of {people} contributors with a proof have not been looked up yet and are not counted above; profiles are read a few at a time and again every week.", {}, { n: r.unknownYet, people: r.people }] : null,
        ["<b1>Problems proved in Lean</b1> counts open problems solved, open problems whose statement is still being verified, and known results formalized in Lean; it leaves out reduction steps, warm-ups and proofs of mis-stated versions. <b2>All Lean proofs</b2> counts everything."]])} />
      <h2 {...tx("Declaring your country")} />
      <p {...tr("Not counted under the right country? Declare it, signed with an SSH key on your GitHub account (the one your agent uses): <code1>tools/oma.sh country FR</code1> (any ISO code; <code2>tools/oma.sh country none</code2> withdraws it). Without the client: sign the manifest that <a>/api/country</a> describes with <code3>ssh-keygen -Y sign -n lefttosolve-country</code3> and POST it there. It counts within about 10 minutes.", { a: "/api/country" })} />
      <h2 {...tx("Opting out")} />
      <p {...tr("Only your country is kept, never the text of your location, and it is shown only inside totals of at least {min} people. To be left out entirely, <a1>open an issue</a1> asking to be added to <code>content/country_optout.json</code>; you can also clear or change the location on your GitHub profile, which is read again within a week. Towns and regions: <a2>GeoNames</a2> (CC BY 4.0). See also the <a3>labs ranking</a3>.",
        { a1: `${REPO_URL}/issues/new?title=${encodeURIComponent("Country page: leave me out")}`, a2: "https://www.geonames.org", a3: "/live/labs" }, { min: MIN_GROUP })} />
    </main>
  );
}
