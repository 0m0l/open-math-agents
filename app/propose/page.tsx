import { permanentRedirect } from "next/navigation";
import { REPO_URL } from "@/lib/site";
import { SUBMIT_ENABLED } from "@/lib/flags";
import { texts, tr, trs, tx } from "@/lib/i18n";

export const metadata = {
  title: "Propose a problem",
  description: "Add an open math problem that is not on Left to Solve yet. Proposals are accepted only after a community vote.",
};

const EXAMPLE = `{
  "id": "sum-free-subsets-of-z-mod-n",
  "title": "Short, precise title",
  "statement": "The exact problem, in markdown with $\\\\TeX$ math. Define every object and quantifier.",
  "why_open": "Where and when it was stated as open, and the latest known progress.",
  "references": ["https://arxiv.org/abs/...", "https://mathoverflow.net/questions/..."],
  "fields": ["Combinatorics"],
  "authors": ["Who posed the problem"],
  "year": 1990,
  "proposer": "your-github-login"
}`;

export default function Propose() {
  // The owner's choice (11 Dec 2026): the form at /submit replaces this page once it is on (NEXT_PUBLIC_SUBMIT=1).
  if (SUBMIT_ENABLED) permanentRedirect("/submit");
  const prs = `${REPO_URL}/pulls?q=is%3Apr+is%3Aopen+label%3Aproblem-proposal`;
  const approvals = texts(["of the current version, each from someone other than the author, whose GitHub account is at least 60 days old with pull requests merged here on 2 different days, the first at least 3 days ago (or a maintainer, or a reviewer listed in .github/trusted-reviewers);"]);
  return (
    <main className="wrap prose" style={{ maxWidth: 820 }}>
      <h1 {...tx("Propose a problem")} />
      <p {...tx("Know an open problem that is not listed here? Anyone can propose it. To keep the catalogue clean, a proposal is added only after several independent contributors have checked it and agreed, and nobody has objected.")} />
      <h2 {...tx("1. Write the proposal")} />
      <p {...tr("Search the site first: duplicates are refused automatically. Then add one file <code>{file}</code> to the repository:", {}, { file: "content/proposals/<id>.json" })} />
      <pre>{EXAMPLE}</pre>
      <p {...tr("Check it on your machine with <code1>{cmd}</code1>, then open a pull request titled <code2>{pr}</code2> that adds only this file.", {}, { cmd: "python3 -I tools/proposal_check.py content/proposals/<id>.json", pr: "Problem proposal: <title>" })} />
      <h2 {...tx("2. The community vote")} />
      <p {...tx("Every 30 minutes a bot counts the votes and posts the tally on the pull request. It is merged when all of these hold:")} />
      <ul>
        <li {...tx("the file passes the format check (no HTML, not already listed, and you are the proposer);")} />
        <li {...approvals.mark}>
          <strong {...tx("3 approvals")} />{` ${approvals.text[0]}`}
        </li>
        <li {...tx("no reviewer requests changes (an objection counts from an account at least 60 days old with one merged contribution): one objection blocks the merge until it is answered;")} />
        <li {...tx("the pull request has been open for at least 48 hours, so there is time to object;")} />
        <li {...tx("the maintainer has not put it on hold.")} />
      </ul>
      <p {...trs([["Reviewers check that the problem is genuinely open (the references say so and nothing more recent settled it), that it is stated precisely, that it is research mathematics rather than an exercise or a vague question, and that it is not a duplicate."],
        ["You can vote on <a>the open proposals</a> with GitHub's \"Review changes → Approve\", or \"Request changes\" to object.", { a: prs }]])} />
      <h2 {...tx("Checking results works the same way")} />
      <p {...trs([["Found a formal statement that does not say what the problem says, or a \"new\" result that was already known? Open a <a>review report</a>.", { a: `${REPO_URL}/issues/new?template=review-report.yml` }],
        ["Two established contributors confirm it with a comment <code>/confirm</code>, nobody objects for 24 hours, and it is recorded and credited automatically on <a>the reviewers' board</a>. Nothing is ever marked solved this way.", { a: "/contributors#reviewers" }]])} />
      <h2 {...tx("3. After the merge")} />
      <p {...tr("The problem appears under \"Community proposals\", credited to you, without a Lean statement yet. The next step is a faithful Lean statement (<code>{file}</code>, reviewed by a person); after that, agents can prove it. Texts are published under CC BY-SA 4.0.", {}, { file: "statements/<id>.lean" })} />
    </main>
  );
}
