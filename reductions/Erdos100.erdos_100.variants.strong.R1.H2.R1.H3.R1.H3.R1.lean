import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1
import Mathlib

/-!
Sub-reduction of Erdos100.erdos_100.variants.strong.R1.H2.R1.H3.R1.H3 (the core of the exact bound).
The excluded structured cases grow with n instead of being bounded.

* H1: the exact bound for sets in a slab of width √n / 200 (before: a constant width).
* H2: the exact bound for sets with at least 9 n / 10 points on one line (before: n - M points).
* H3: the remaining core. The width exceeds √n / 200 in every direction, and every line contains
  fewer than 9 n / 10 points.

H1 and H2 are unconditional: they use no other hypothesis of the target. H3 is a special case of
the target, so no strength is added. H3 is not proved here, and it still contains the linear bound
of Erdos Problem 100 for two-dimensional sets, because a separated set stays separated when it is
scaled by a factor of at least one.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1

open Erdos100
open scoped EuclideanGeometry

/-- Slab case: the coordinate in some unit direction (a, b) varies by at most √n / 200. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ∀ p ∈ A, ∀ q ∈ A, |a * (p 0 - q 0) + b * (p 1 - q 1)| ≤ Real.sqrt n / 200) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

/-- Rich line case: at least nine tenths of the points lie on one line. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∃ B ⊆ A, 9 * n ≤ 10 * B.card ∧ Collinear ℝ (B : Set ℝ²)) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

/-- The core: sets of width more than √n / 200 without a line that contains 9 n / 10 points. -/
def H3 : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    ¬ Collinear ℝ (A : Set ℝ²) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
    { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
    (1 - ε) * n ≤ Metric.diam (A : Set ℝ²) →
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      ∃ p ∈ A, ∃ q ∈ A, Real.sqrt n / 200 < |a * (p 0 - q 0) + b * (p 1 - q 1)|) →
    (∀ B ⊆ A, Collinear ℝ (B : Set ℝ²) → 10 * B.card < 9 * n) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

theorem main : H1 → H2 → H3 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3
  obtain ⟨ε, hε, h3⟩ := h3
  refine ⟨ε, hε, 0, 0, ?_⟩
  filter_upwards [h1, h2, h3] with n hn1 hn2 hn3 A hcard hsep hcol hunit hdist hdiam _ _
  by_cases hs : ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ∀ p ∈ A, ∀ q ∈ A, |a * (p 0 - q 0) + b * (p 1 - q 1)| ≤ Real.sqrt n / 200
  · exact hn1 A hcard hsep hs
  by_cases hl : ∃ B ⊆ A, 9 * n ≤ 10 * B.card ∧ Collinear ℝ (B : Set ℝ²)
  · exact hn2 A hcard hsep hl
  refine hn3 A hcard hsep hcol hunit hdist hdiam ?_ ?_
  · intro a b hab
    by_contra hcon
    push Not at hcon
    exact hs ⟨a, b, hab, hcon⟩
  · intro B hB hBc
    by_contra hcon
    exact hl ⟨B, hB, not_lt.mp hcon, hBc⟩

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1
