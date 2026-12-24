import Mathlib

/-!
# Properties of the inverse participation ratio of a residual vector

Source: https://arxiv.org/abs/2606.01232, Lemma 4 and inequalities (10)-(12) in the proof of
Theorem 5 (Evan Coleman, "Residual-Weighted Randomized Jacobi: Sharpened Bounds via Residual
Concentration and Asynchronous Extension")

For a nonzero vector `r ∈ ℝⁿ` the inverse participation ratio (Definition 1) is
`ν²(r) = n ‖r‖₄⁴ / ‖r‖₂⁴ = n (∑ r_j⁴) / (∑ r_j²)²`. Lemma 4 states:

* (i) `ν²(r) ≥ 1`, with equality exactly when all `|r_j|` are equal;
* (ii) `ν²(r) ≤ n`, with equality exactly when `r` has exactly one nonzero component;
* (iii) `ν²(c r) = ν²(r)` for every `c ≠ 0`.

The last conjunct is the deterministic estimate that sharpens the convergence rate in
Theorem 5: if the diagonal entries `d_j = A_jj` are positive and bounded by `D = A_max`,
then the expected progress `(∑ r_j⁴ / d_j) / ‖r‖₂²` of residual-squared sampling is at
least `ν²(r) ‖r‖₂² / (n D)`.

Modelling notes: item (iv) of Lemma 4 (that `ν²` depends only on the shape of the
normalized squared residual distribution) is an informal restatement of (iii) and is not
stated separately. The probabilistic and spectral parts of Theorem 5, and the paper's
asynchronous results and open questions, are not what is stated here.
-/

namespace OMA.S_arxiv_2606_01232

/-- The inverse participation ratio `ν²(r) = n (∑ r_j⁴) / (∑ r_j²)²` of Definition 1. -/
noncomputable def ipr {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  (n : ℝ) * (∑ j, r j ^ 4) / (∑ j, r j ^ 2) ^ 2

/-- Lemma 4 (i)-(iii), and the progress bound (10)-(12) from the proof of Theorem 5. -/
theorem main : ∀ (n : ℕ) (r : Fin n → ℝ), r ≠ 0 →
    (1 ≤ ipr r ∧ (ipr r = 1 ↔ ∀ i j, |r i| = |r j|)) ∧
    (ipr r ≤ n ∧ (ipr r = n ↔ ∃! j, r j ≠ 0)) ∧
    (∀ c : ℝ, c ≠ 0 → ipr (c • r) = ipr r) ∧
    (∀ (d : Fin n → ℝ) (D : ℝ), (∀ j, 0 < d j) → (∀ j, d j ≤ D) →
      ipr r * (∑ j, r j ^ 2) / (n * D) ≤ (∑ j, r j ^ 4 / d j) / (∑ j, r j ^ 2)) := by
  sorry

end OMA.S_arxiv_2606_01232
