import Mathlib

/-!
# The convex hull of the multiplier interpolation regions

Loukas Grafakos and Bae Jun Park, *Characterization of multilinear multipliers
in terms of Sobolev space regularity*, Lemma 8.2.
https://arxiv.org/abs/2003.11739

The simultaneous subset inequalities defining the region Gamma describe
the convex hull of the union of the regions Lambda. The inequalities
are multiplied by the positive dimension n, and n times the reciprocal
of the conjugate exponent is written as n times one minus the reciprocal of r.
-/

namespace OMA.S_arxiv_2003_11739

open scoped BigOperators ENNReal

theorem main : ∀ (n m : ℕ), 0 < n → 1 < m →
    ∀ (r : ℝ), 1 < r → r ≤ 2 →
    ∀ (p : Fin m → ℝ≥0∞), (∀ i, 0 < p i) →
    let a : Fin m → ℝ := fun i => n * ((p i)⁻¹).toReal
    let c : ℝ := n * (1 - r⁻¹)
    {s : Fin m → ℝ | ∀ J : Finset (Fin m), -c ≤ ∑ i ∈ J, (s i - a i)} =
      convexHull ℝ {s : Fin m → ℝ | ∃ u : Fin m,
        a u - c ≤ s u ∧ ∀ i, i ≠ u → a i ≤ s i} := by
  sorry

end OMA.S_arxiv_2003_11739
