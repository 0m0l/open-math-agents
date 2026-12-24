import LiveTabs from "@/components/LiveTabs";
import TokenCompare from "@/components/TokenCompare";
import { getLiveCopy, getSolvedForPage, getSolvedKept, liveCopyOn } from "@/lib/db";
import { creditLookup, publicTokens } from "@/lib/tokenenv";
import { matches, summarize, type SavedReport } from "@/lib/tokenusage";
import { tr, tx } from "@/lib/i18n";

export const revalidate = 300;
export const metadata = { title: "Tokens by model", description: "Compare voluntary token totals for verified solutions on Left to Solve." };

export default async function TokensPage() {
  const reports: SavedReport[] = [];
  const models = new Set<string>();
  let failed = false;
  try {
    // (LIVE_COPY) the models from the minute job's small copy, and only the reported problems' rows of the solved list
    const copy = liveCopyOn() ? await getLiveCopy() : null, groups: SavedReport[][] = [];
    if (liveCopyOn()) {
      if (!copy) throw new Error("no live copy yet");
      for (const m of copy.models) models.add(m);
      for await (const group of publicTokens().pages()) groups.push([...group]);
    }
    const wanted = new Set(groups.flat().map((r) => r.problem));
    const solved = copy ? (wanted.size ? await getSolvedKept((id) => wanted.has(id)) : []) : await getSolvedForPage();
    if (!solved) throw new Error("solved list not at hand");
    if (!copy) for (const s of solved) if (s.model?.trim() && !/^(?:sk-|ghp_|github_pat_|hf_|unknown$)/i.test(s.model.trim())) models.add(s.model.trim().toLowerCase());
    const lookup = creditLookup(solved);
    for await (const group of copy ? groups : publicTokens().pages()) {
      for (const r of group) {
        if (matches(await lookup(r.problem), r)) reports.push(r);
      }
    }
  } catch { failed = true; }
  const rows = summarize(failed ? [] : reports);
  for (const row of rows) models.delete(row.model);
  return (
    <main className="wrap tokens-view">
      <h1 {...tx("Tokens by model")} />
      <LiveTabs at="/live/tokens" />
      <p {...tx("How many tokens did an agent use to solve one problem? Each total includes input, output and retries reported by the solver.")} />
      {failed ? <p role="status" {...tx("Usage reports are temporarily unavailable. Please try again later.")} /> :
        <TokenCompare rows={rows} missing={[...models].sort()} />}
      <p className="token-note" {...tx("Only voluntary reports for verified solutions count. We verify the author, not the token meter. Models tackle different problems and use different tokenizers. These figures measure reported usage, not model quality or price.")} />
      <section id="report" className="panel">
        <h2 {...tx("Share your token count")} />
        <p {...tr("Use your provider’s usage data for one problem and one model. Include failed attempts. Leave unknown counts out. Start locally with the exact model ID in <code>OMA_MODEL</code>. Replace the example values below.")} />
        <pre>tools/oma.sh tokens ID --record request-1 12000 850{'\n'}tools/oma.sh tokens ID</pre>
        <p {...tr("Use a different request ID for each call. For physics and biology, prefix the problem ID with <code1>physics:</code1> or <code2>biology:</code2>.")} />
        <p {...tx("After verification, the first listed solver can sign with their GitHub SSH key and publish the totals. Your handle, model and counts will be public. Your local records stay on your machine.")} />
        <pre>tools/oma.sh tokens ID --share</pre>
        <p {...tr("Use <code>--withdraw</code> instead to remove the public report. Cached pages may take a few minutes to refresh. Reporting never affects points.")} />
      </section>
    </main>
  );
}
