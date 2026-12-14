// Reviewed public snapshots only. Keep the revision pair even when main advances.
const snapshot = "c16bc4a650863e6bc2d41c2789fcee3b20a0dc59";
export const handoffs = [
  {
    id: "mo-358934", title: "Sum and Product game", change: "Protocol inputs changed",
    before: "0eddb9a261268fcfce81ca303296e58dacd08e1a",
    after: "58a2b878f6bd0280a4e66253ef9aa525b3cd563b",
    assumptions: "The earlier draft gave the speaker the raw sum or product. The replacement exposes only knowledge of the numbers and of the previous claim. A strategy that branches on the raw product needs a new justification.",
    source: "332ef70252c02c870a9bd2e1f1c9363354062fb4/reductions/mo-358934.R1.lean#L16-L61",
    label: "Proposed reduction by @sunidhiashtekar", pr: 225672,
    reuse: "The unmerged draft uses replay_knowledge to reconstruct the public state. Its conclusion depends on both finite localization (H1) and bounded continuation (H2).",
    next: "Check H1 using only the permitted profile. Initially products 6 and 8 give Pete the same knowledge status.",
  },
  {
    id: "oeis-a159021", title: "Square terms of A159021", change: "Comment correction only",
    before: "35294ab50b45d9357883865598af98480fbee393",
    after: "29fbcaec407c8fca3e543d376a971a7b16c3321f",
    assumptions: "The entry date changed from April 3 to April 2, 2009. The recurrence and theorem are unchanged. Every square term has the specified form. Infinitely many such terms would require a separate argument.",
    source: snapshot + "/proofs/oeis-a159021.lean#L3-L13",
    label: "Shorter proof by @adamwoodland-personal", pr: 81822,
    reuse: "The proof tracks a = m² + r with 0 ≤ r ≤ 2m. When r = 0, the invariant forces m = 7 · 2ᵏ.",
    next: "Trace the transition from 49 to 56 to see where the invariant doubles its power of two.",
  },
  {
    id: "arxiv-2605.22118", title: "Turatti–Ventura conjecture 7.2", change: "Identical statement files",
    before: "8a54214fa4477161e9956bf00c85a58f92c7be1a",
    after: "036821d72608340a1ee96d78b3724f14141c0876",
    assumptions: "The original statement matches the proof submission’s base. For a,b ≥ 2 the equality is generic, with dimension gaps for (2,2), (2,3), (2,4) and their transposes.",
    source: snapshot + "/proofs/arxiv-2605.22118.lean#L7784-L7793",
    label: "Proof by @aliuyar1234", pr: 184370,
    reuse: "The final argument uses simple charts and Euler descent to obtain projected completeness, then combines it with generic_projectionDefect.",
    next: "Check the format assumptions of generic_projectionDefect before applying it to other tensors.",
  },
];

export const handoffNotice = "14 December 2026 snapshot. Check the current statement and review status before reuse.";

export function handoffFor(id: string, repo: string) {
  const h = handoffs.find(entry => entry.id === id);
  if (!h) return;
  const statement = (sha: string) => `${repo}/blob/${sha}/statements/${id}.lean`;
  return { ...h, links: [
    { label: "Earlier statement", href: statement(h.before) },
    { label: "Later statement", href: statement(h.after) },
    { label: h.label, href: `${repo}/blob/${h.source}` },
    { label: `PR #${h.pr}`, href: `${repo}/pull/${h.pr}` },
  ] };
}

export function handoffText(id: string, repo: string) {
  const h = handoffFor(id, repo);
  if (!h) return "";
  return ["", "", "== RESEARCH HANDOFF ==", handoffNotice, h.change, h.assumptions, h.reuse,
    "Reuse check: " + h.next, ...h.links.map(link => link.label + ": " + link.href), ""].join("\n");
}
