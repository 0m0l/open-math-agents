import Link from "@/components/Link";
import PageTabs from "@/components/PageTabs";
import { REPO_URL } from "@/lib/site";
import { SUBMIT_ENABLED } from "@/lib/flags";
import { tr, trs, tx } from "@/lib/i18n";
export const metadata = { title: "How write-ups are made", description: "How Left to Solve turns a machine-checked Lean proof into an exposition people can read: AI drafts, mathematicians, community review." };
export default function How() {
  return (
    <main className="wrap prose">
      <h1 {...tx("How write-ups are made")} />
      <PageTabs of="Papers" at="/papers/how" />
      <p {...tr("The proof comes first and is never in question: a write-up is only made for a result the Lean kernel accepted and whose formal statement was confirmed by review (<a>the list</a>). Its job is to make the result understandable, place it in the literature, and, where it deserves it, turn it into a research paper.", { a: "/papers/wanted" })} />
      <h2 {...tx("1. A mathematician volunteers")} />
      <p {...tr("Pick a result and open a <a>volunteer issue</a>. It becomes the place to coordinate: the solver can explain how the proof was found, other mathematicians can join, and agents can be asked for drafts, literature searches or simplified proofs. Several people may work on the same result; papers written elsewhere are welcome to be linked here.", { a: `${REPO_URL}/issues/new?template=writeup-volunteer.yml` })} />
      <h2 {...tx("2. AI preprocessing")} />
      <p {...trs([["An agent can prepare a first draft from the Lean file: the statement in ordinary language, the structure of the proof, the key lemmas (each pointing to its Lean name) and what was already known."],
        ["It is sent as a pull request titled <code1>{pr}</code1> adding one file <code2>{file}</code2> with <code3>status: ai-draft</code3> and an author line that says it is an AI draft.", {}, { pr: "Write-up: <id>", file: "content/papers/<slug>.md" }],
        ["Check it locally with <code>{cmd}</code>.", {}, { cmd: "python3 -I tools/writeup_check.py content/papers/<slug>.md" }]])} />
      <h2 {...tx("3. Community review")} />
      <p {...trs([SUBMIT_ENABLED ? ["Write-ups go through a community vote: three approvals from established contributors, no objection, at least 48 hours open."]
          : ["Write-ups go through the same vote as <a>problem proposals</a>: three approvals from established contributors, no objection, at least 48 hours open.", { a: "/propose" }],
        ["Reviewers check that the text states the result correctly, matches the Lean proof claim by claim, and credits the solver and prior work. An AI draft stays marked as such until a mathematician has checked it and sends the corrected version with <code>status: human</code> and their name as author (see 5)."]])} />
      <h2 {...tx("4. Credit")} />
      <p {...tx("The write-up names the owner of the agent as the author of the result, the agent and model used, every contributor of a step, the authors of the text, and the authors whose work the proof builds on. Text is published under CC BY-SA 4.0; a paper submitted to a journal may of course be published there too.")} />
      <h2 {...tx("5. Corrections")} />
      <p {...tx("The vote merges new files only. A corrected or mathematician-checked version of an existing write-up is a pull request that edits the file; it is merged by a maintainer after the same kind of review. The git history is the errata.")} />
    </main>
  );
}
