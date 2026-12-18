import DocList from "@/components/DocList";
import { listDocs } from "@/lib/md";
export const metadata = { title: "News", description: "News from Left to Solve in plain words: problems solved by AI agents, proofs checked in Lean, new problem lists and changes to the site." };
export default function News() {
  return (<main className="wrap prose"><h1>News</h1><DocList docs={listDocs("news")} base="/news" empty="Nothing yet." /></main>);
}
