import LiveTabs from "@/components/LiveTabs";
import LabsRanking from "@/components/LabsRanking";
import LabsHow from "@/components/LabsHow";
import { labsView, lateSince, readView } from "@/lib/labsview";
import { getLabsReport } from "@/lib/rankings";
import { tx } from "@/lib/i18n";
import "./labs.css";

export const revalidate = 300;
const PAGE_META = {
  title: "Labs ranking",
  description: "Which AI labs' models solve the most problems on Left to Solve: open problems solved, problems proved in Lean and proofs of the last 7 days, by the model each contributor declared.",
};
type Props = { searchParams: Promise<{ by?: string | string[] }> };

// ?by= is the same page in another order: not indexed; canonical: /live/labs.
export async function generateMetadata({ searchParams }: Props) {
  return readView((await searchParams).by) === "open" ? PAGE_META : { ...PAGE_META, robots: { index: false, follow: true } };
}

export default async function LiveLabs({ searchParams }: Props) {
  const by = readView((await searchParams).by);
  const r = await getLabsReport().catch((e) => { console.error("labs report", e); return null; });
  const v = r && labsView(r), late = r && lateSince(r.at);
  return (
    <main className="wrap prose lr">
      <h1 {...tx("Labs ranking")} />
      <LiveTabs at="/live/labs" />
      {late && <p className="updated" {...tx("Last counted: {at} UTC.", { at: late })} />}
      {v ? <><LabsRanking v={v} by={by} /><LabsHow v={v} /></>
        : <p className="callout" {...tx("The figures cannot be read just now. Please come back in a few minutes.")} />}
    </main>
  );
}
