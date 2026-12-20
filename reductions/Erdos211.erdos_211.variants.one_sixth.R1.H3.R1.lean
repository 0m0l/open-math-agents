import OMAReductions.R_Erdos211_erdos_211_variants_one_sixth_R1
import Mathlib

/-!
# The residual pair-count inequality, split on the presence of a four-point line

Credit: redJ worker.

The parent reduction leaves the residual pair-count inequality for planar
configurations whose maximum line multiplicity `m` satisfies `4 ≤ m < n/3`:
the sum of `(r - 3)(r + 2)` over the determined lines, `r` the multiplicity
of each line, is at most `(m - 1) n + δ n²`. This reduction splits it by the
one structural case the proof turns on:

* `H1`, the line-poor case: when no determined line carries four points,
  every multiplicity is at most three, every summand `(r - 3)(r + 2)` is
  non-positive, and the sum is at most `0`. This is a standalone elementary
  lemma, strictly weaker than the parent inequality.
* `H2`, the line-rich case: the parent inequality restricted to
  configurations that have a determined line with at least four points. The
  extra hypothesis makes it strictly weaker than the parent statement.

`main` takes the constants of `H2`, raises them to `max 2 N`, splits on
whether a four-point line exists, and in the line-poor case chains `H1`
with the non-negativity of the right-hand side (`m ≥ 4`, `δ > 0`).
-/

open EuclideanGeometry Erdos211
open scoped BigOperators Classical

namespace OMA.R_Erdos211_erdos_211_variants_one_sixth_R1_H3_R1

/-- The line-poor case: with every line carrying at most three points, the
pair-count sum is non-positive. -/
def H1 : Prop :=
  ∀ s : Finset ℝ², 2 ≤ s.card →
    (∀ L : AffineSubspace ℝ ℝ², IsLine L → (s.filter fun p => p ∈ L).card ≤ 3) →
    (∑ L ∈ determinedLines s,
      (((s.filter fun p => p ∈ L).card : ℝ) - 3) *
        (((s.filter fun p => p ∈ L).card : ℝ) + 2)) ≤ 0

/-- The line-rich case: the residual inequality, restricted to
configurations with a determined line of at least four points. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (s : Finset ℝ²) (m : ℕ),
    N ≤ s.card → 4 ≤ m → 3 * m < s.card →
    (∀ L : AffineSubspace ℝ ℝ², IsLine L → (s.filter fun p => p ∈ L).card ≤ m) →
    (∃ L₀ : AffineSubspace ℝ ℝ², IsLine L₀ ∧ 4 ≤ (s.filter fun p => p ∈ L₀).card) →
    (∑ L ∈ determinedLines s,
      (((s.filter fun p => p ∈ L).card : ℝ) - 3) *
        (((s.filter fun p => p ∈ L).card : ℝ) + 2)) ≤
      ((m : ℝ) - 1) * (s.card : ℝ) + δ * (s.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos211_erdos_211_variants_one_sixth_R1.H3 := by
  intro hpoor hrich δ hδ
  obtain ⟨N, hcase⟩ := hrich δ hδ
  refine ⟨max 2 N, fun s m hs hm h3m hmax => ?_⟩
  have hN : N ≤ max 2 N := Nat.le_max_right _ _
  have h2 : 2 ≤ max 2 N := Nat.le_max_left _ _
  by_cases h4 : ∃ L₀ : AffineSubspace ℝ ℝ², IsLine L₀ ∧ 4 ≤ (s.filter fun p => p ∈ L₀).card
  · exact hcase s m (by omega) hm h3m hmax h4
  · have hmult : ∀ L : AffineSubspace ℝ ℝ², IsLine L → (s.filter fun p => p ∈ L).card ≤ 3 := by
      intro L hL
      by_contra h
      exact h4 ⟨L, hL, by omega⟩
    have hR : (0 : ℝ) ≤ ((m : ℝ) - 1) * (s.card : ℝ) + δ * (s.card : ℝ) ^ 2 := by
      have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hc : (0 : ℝ) ≤ (s.card : ℝ) := by positivity
      have h1 : (0 : ℝ) ≤ ((m : ℝ) - 1) * (s.card : ℝ) := mul_nonneg (by linarith) hc
      have hsq : (0 : ℝ) ≤ δ * (s.card : ℝ) ^ 2 := mul_nonneg (le_of_lt hδ) (sq_nonneg _)
      linarith
    exact (hpoor s (by omega) hmult).trans hR

end OMA.R_Erdos211_erdos_211_variants_one_sixth_R1_H3_R1