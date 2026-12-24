import Mathlib

/-!
# Geometrical properties of the mean-median map

Source: https://arxiv.org/abs/1806.10184
Credit: Sudharsan Rajendiran

The mean-median map: start with the multiset {0, x, 1} and repeatedly append a new number chosen
so that the mean of the enlarged multiset equals the median of the current one. The limit
function sends x to the limit of the medians. Based on computations, the abstract
(arXiv 1806.10184) conjectures that the Hausdorff dimension of the graph of the limit function
of the set [0, x, 1] is greater than 1.

Conventions: the multiset after k steps is the list terms x k (length k + 3). The median of a list
of length m is the middle element of its sorted version if m is odd, and the average of the two
middle elements if m is even. If l has length m, sum S and median M, the next term is
(m + 1) M - S. The limit function is considered on the interval 0 ≤ x ≤ 1 (the standard domain;
by the symmetry x ↦ 1 - x it is determined by its values on [0, 1/2]). To avoid junk values,
the graph is the set of pairs (x, y) with x in [0, 1] such that the medians tend to y; the
Hausdorff dimension is taken in ℝ × ℝ (its product metric is bi-Lipschitz equivalent to the
Euclidean one, so the dimension is the usual one).
-/

namespace OMA.S_arxiv_1806_10184

/-- The median of a finite list of reals. -/
noncomputable def median (l : List ℝ) : ℝ :=
  let s := l.insertionSort (· ≤ ·)
  if l.length % 2 = 1 then s.getD (l.length / 2) 0
  else (s.getD (l.length / 2 - 1) 0 + s.getD (l.length / 2) 0) / 2

/-- The next term of the mean-median map: the mean of l ++ [next l] is the median of l. -/
noncomputable def next (l : List ℝ) : ℝ := (l.length + 1 : ℝ) * median l - l.sum

/-- The list of numbers after k steps of the mean-median map started at {0, x, 1}. -/
noncomputable def terms (x : ℝ) : ℕ → List ℝ
  | 0 => [0, x, 1]
  | k + 1 => terms x k ++ [next (terms x k)]

/-- The graph of the limit function on [0, 1]: pairs (x, y) with the medians tending to y. -/
def limitGraph : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    Filter.Tendsto (fun k => median (terms p.1 k)) Filter.atTop (nhds p.2)}

theorem main : 1 < dimH limitGraph := by
  sorry

end OMA.S_arxiv_1806_10184
