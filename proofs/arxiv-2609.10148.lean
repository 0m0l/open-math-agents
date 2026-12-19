import OMAStatements.S_arxiv_2609_10148

/-!
# arXiv 2609.10148: extremal restricted sumsets need not be arithmetic progressions

Counterexample modulo `p = 11`: `A = {0, 1, 2, 4}` and `B = {0, 1, 2, 3, 4}`.
The restricted sumset `{a + b : a ∈ A, b ∈ B, a ≠ b}` is `{1, …, 7}`, which has
`7 = |A| + |B| - 2` elements, and `|A| = 4 ≠ 5 = |B|`, `|A| + |B| = 9 ≤ 11`.
But `A` is not an arithmetic progression modulo `11` (a finite check over all first terms and
differences).
-/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_10148.main) := by
  intro h
  have pair := h 11 (by decide) {0, 1, 2, 4} {0, 1, 2, 3, 4}
  revert pair
  unfold OMA.S_arxiv_2609_10148.IsArithProg
  decide +kernel
