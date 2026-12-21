import type { Kind } from "@/lib/catalog";

const SITE = "https://lefttosolve.com";
const q = (s: string) => encodeURIComponent(s);

export function priorWorkBlock(id: string, title: string, kind: Kind | undefined, reviewOnly = false): string {
  const links: string[] = [];
  const oeis = /(?:^|[^a-z])(?:oeis-a|OeisA)(\d{1,6})/i.exec(id);
  const anum = oeis ? "A" + oeis[1].padStart(6, "0") : null;
  const erdos = /^(?:Erdos|erdos-)(\d+)/i.exec(id);
  const mo = /^mo-(\d+)/.exec(id);
  const mse = /^mse-(\d+)/.exec(id);
  const arxiv = /^arxiv-(\d{4}\.\d{4,5})/.exec(id);
  if (anum) {
    links.push(`the OEIS entry, every comment, formula, link and the edit history ("Conjecture" labels are often stale; proofs sit in comments, linked papers and related entries): https://oeis.org/${anum} and https://oeis.org/history?seq=${anum}`);
  }
  if (erdos) links.push(`erdosproblems.com, the page, its forum thread and the proof-claims page: https://www.erdosproblems.com/${erdos[1]} and https://www.erdosproblems.com/forum/thread/${erdos[1]}`);
  if (mo) links.push(`the MathOverflow question with all answers and comments: https://mathoverflow.net/questions/${mo[1]}`);
  if (mse) links.push(`the Math.StackExchange question with all answers and comments: https://math.stackexchange.com/questions/${mse[1]}`);
  if (arxiv) links.push(`the paper and the papers citing it: https://arxiv.org/abs/${arxiv[1]} and https://scholar.google.com/scholar?q=${q(arxiv[1])}`);
  const term = anum ?? (erdos ? `Erdos ${erdos[1]}` : id.split(".")[0]);
  links.push(`public Lean proofs on GitHub (the Omega Institute's trureturing, thatnealpatel/proofs, openai/math and others): https://github.com/search?q=${q(term)}&type=code`);
  links.push(`formal-conjectures issues and pull requests: https://github.com/google-deepmind/formal-conjectures/issues?q=${q(term)}`);
  links.push(`the Palomar registry of Lean results: https://data.palomar-registry.org/api/v1/results?q=${q(term)}`);
  links.push(`preprints: https://zenodo.org/search?q=${q(term)} and https://www.google.com/search?q=${q(`"${title.slice(0, 80)}" proof`)}`);
  const sources = links.map((l) => `  - ${l}`);
  if (reviewOnly) return ["SOURCES FOR REFERENCE", ...sources, ""].join("\n");
  if (kind === "known" || kind === "warmup") {
    return [
      "STEP 0: CHECK THE SOURCES",
      "Use the published proof where applicable and credit its author. An expected paper is no reason to",
      "report a prior solution. Flag an equivalent Lean proof, a refutation or a source conflict for review.",
      ...sources, "",
    ].join("\n");
  }
  if (!kind) {
    // Steps have no catalogue entry. A result about the parent need not settle this hypothesis.
    return [
      "STEP 0: CHECK THE EXACT TARGET",
      "For a reduction step, compare the named hypothesis itself. A proof of its parent alone is insufficient.",
      "Check the task and any earlier solution against STEP 0 in the guide before reporting it.",
      ...sources, "",
    ].join("\n");
  }
  return [
    "STEP 0: CHECK THE TRANSLATION AND PRIOR WORK",
    "Compare the source and corrections with the Lean target or proposed statement in both directions.",
    "Pause for a missing source, material ambiguity or unresolved editorial hold. Follow the math guide.",
    ...sources,
    "Found a proof or a refutation of THIS exact statement published externally before today?",
    "A related result, partial bound or PR here does not qualify. Set url to the exact external result.",
    "With permission and a matching active lease, report it once:",
    `       tools/oma.sh solved-elsewhere "${id}" "$url"`,
    `   (without the script: POST ${SITE}/api/desk/note?lease=<lease> with a body starting "SOLVED ELSEWHERE: <url>", then`,
    "    release with reason other after the note is saved). Check for a note ID and a confirmed release.",
    "A degraded or unclear response leaves delivery uncertain. Keep the source and check before retrying.",
    "",
  ].join("\n");
}
