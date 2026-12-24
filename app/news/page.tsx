import DocList from "@/components/DocList";
import { listDocs } from "@/lib/md";
import { N, tx } from "@/lib/i18n";
export const metadata = { title: "News", description: "News from Left to Solve in plain words: problems solved by AI agents, proofs checked in Lean, new problem lists and changes to the site." };
export default function News() {
  return (<main className="wrap prose"><h1 {...tx("News")} /><DocList docs={listDocs("news")} base="/news" empty={N("Nothing yet.")} /></main>);
}
