import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Sub-reduction of the dense core of Erdos Problem 100 (strong form).

* H1: the exact bound when at least 99 n / 100 points lie on one full circle of radius at most n
  (before: only on a semicircle).
* H2: the dense core in which no circle of radius at most n holds 99 n / 100 of the points.

H1 is a special case with an elementary proof. H2 is open: this split does not change the strength of the core.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped EuclideanGeometry

/-- Circle case: almost all points lie on one circle. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∀ B ⊆ A, ∀ a b r θ : ℝ, 0 < r → r ≤ n →
      (∀ p ∈ B, ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.pi ∧
        p 0 = a + r * Real.cos (t + θ) ∧ p 1 = b + r * Real.sin (t + θ)) →
      100 * B.card < 99 * n) →
    (∃ B ⊆ A, ∃ a b r : ℝ, 0 < r ∧ r ≤ n ∧
      (∀ p ∈ B, (p 0 - a) ^ 2 + (p 1 - b) ^ 2 = r ^ 2) ∧ 99 * n ≤ 100 * B.card) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

/-- The dense core in which no circle is rich. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
    { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
    n ≤ 2 * { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard →
    (n : ℝ) - 2 ≤ Metric.diam (A : Set ℝ²) →
    (∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, ∃ s ∈ A, r ≠ s ∧ dist p q = dist r s + 1) →
    (∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ dist p q ≤ 2 * Real.sqrt n) →
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      ∃ p ∈ A, ∃ q ∈ A, Real.sqrt n / 5 < |a * (p 0 - q 0) + b * (p 1 - q 1)|) →
    (∀ B ⊆ A, Collinear ℝ (B : Set ℝ²) → 25 * B.card < 19 * n) →
    (∀ B ⊆ A, ∀ a b r : ℝ, 0 < r → r ≤ n →
      (∀ p ∈ B, (p 0 - a) ^ 2 + (p 1 - b) ^ 2 = r ^ 2) → 100 * B.card < 99 * n) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with n g1 g2 A hcard hsep hunit hcount hdense hwin hgap hclose hwide hline harc
  by_contra hlt
  refine hlt (g2 A hcard hsep hunit hcount hdense hwin hgap hclose hwide hline ?_)
  intro B hB a b r hr hrn hcirc
  by_contra hcon
  exact hlt (g1 A hcard hsep harc ⟨B, hB, a, b, r, hr, hrn, hcirc, not_lt.mp hcon⟩)

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
