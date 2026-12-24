import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1
import Mathlib

/-!
Sub-reduction of Erdos100.erdos_100.variants.strong.R1.H2.R1.H3 (from diameter (1 - ε) * n to diameter n - 1).

* H1: the exact bound for sets in a slab of fixed width w.
* H2: the exact bound for sets with all but M points on one line, for fixed M.
* H3: the remaining core. The set is in no slab of width w and no line contains n - M of its points.

H1 and H2 are unconditional: they use no other hypothesis of the target. H3 is a special case of
the target, so no strength is added. H3 is open. A separated set stays separated when it is scaled
by a factor of at least one, so the lower bound (1 - ε) * n on the diameter is not a real
restriction, and H3 still contains the linear bound asked for in Erdos Problem 100.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1

open Erdos100
open scoped EuclideanGeometry

/-- Slab case: the coordinate in some unit direction (a, b) varies by at most w. -/
def H1 : Prop :=
  ∀ w : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ∀ p ∈ A, ∀ q ∈ A, |a * (p 0 - q 0) + b * (p 1 - q 1)| ≤ w) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

/-- Almost collinear case: all but M points lie on one line. -/
def H2 : Prop :=
  ∀ M : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∃ B ⊆ A, n ≤ B.card + M ∧ Collinear ℝ (B : Set ℝ²)) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

/-- The core: the target for sets that are in no thin slab and are not almost collinear. -/
def H3 : Prop :=
  ∃ ε > (0 : ℝ), ∃ w : ℝ, ∃ M : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    ¬ Collinear ℝ (A : Set ℝ²) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
    { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
    (1 - ε) * n ≤ Metric.diam (A : Set ℝ²) →
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      ∃ p ∈ A, ∃ q ∈ A, w < |a * (p 0 - q 0) + b * (p 1 - q 1)|) →
    (∀ B ⊆ A, Collinear ℝ (B : Set ℝ²) → B.card + M < n) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

theorem main : H1 → H2 → H3 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1.H3 := by
  intro h1 h2 h3
  obtain ⟨ε, hε, w, M, h3⟩ := h3
  refine ⟨ε, hε, ?_⟩
  filter_upwards [h1 w, h2 M, h3] with n hn1 hn2 hn3 A hcard hsep hcol hunit hdist hdiam
  by_cases hs : ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ∀ p ∈ A, ∀ q ∈ A, |a * (p 0 - q 0) + b * (p 1 - q 1)| ≤ w
  · exact hn1 A hcard hsep hs
  by_cases hl : ∃ B ⊆ A, n ≤ B.card + M ∧ Collinear ℝ (B : Set ℝ²)
  · exact hn2 A hcard hsep hl
  refine hn3 A hcard hsep hcol hunit hdist hdiam ?_ ?_
  · intro a b hab
    by_contra hcon
    push Not at hcon
    exact hs ⟨a, b, hab, hcon⟩
  · intro B hB hBc
    by_contra hcon
    exact hl ⟨B, hB, not_lt.mp hcon, hBc⟩

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1
