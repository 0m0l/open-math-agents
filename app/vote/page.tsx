import type { Metadata } from "next";
import { notFound } from "next/navigation";
import VoteBoard from "@/components/VoteBoard";
import css from "@/components/Vote.module.css";
import { VOTE_ENABLED } from "@/lib/flags";
import { voteTotals, votingOpen } from "@/lib/vote";

// The same page for everybody, stored for a minute (worker/entry.ts): nothing of the visitor is read here.
export const revalidate = 60;
export const metadata: Metadata = !VOTE_ENABLED ? {} : {
  title: "Vote for the next fields",
  description: "Which field should Left to Solve open next? See what people chose, and vote for three.",
  alternates: { canonical: "/vote" },
};

export default async function VotePage() {
  if (!VOTE_ENABLED) notFound();
  return (
    <main className={`wrap ${css.page}`}>
      <VoteBoard totals={await voteTotals()} open={votingOpen()} />
      {/* Without scripts the whole list is there to read; choosing needs them. */}
      <noscript><style>{".vote-list article[hidden]{display:grid!important}"}</style><p className="callout">Voting and searching need JavaScript. The whole list is above.</p></noscript>
    </main>
  );
}
