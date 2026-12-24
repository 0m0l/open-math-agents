import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Sub-reduction of the dense core of Erdos Problem 100 (strong form).

Let k be the number of positive distances and let d be the smallest one.

* H1: the exact bound when n <= k + d (before: only when n - 1 <= k).
* H2: the dense core with k + d < n, where d <= 2 sqrt n is attained by a closest pair.

H1 is elementary. H2 is open: this split does not change the strength of the core.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped EuclideanGeometry

/-- Count case: the number of distances plus the smallest distance is at least n. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist u v ≤ dist p q) ∧
      (n : ℝ) ≤ { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard + dist u v) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

/-- The dense core, with a closest pair and the sharper count of distances. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
    n ≤ 2 * { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard →
    (n : ℝ) - 2 ≤ Metric.diam (A : Set ℝ²) →
    (∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, ∃ s ∈ A, r ≠ s ∧ dist p q = dist r s + 1) →
    (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist u v ≤ dist p q) ∧
      dist u v ≤ 2 * Real.sqrt n ∧
      { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard + dist u v < (n : ℝ)) →
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      ∃ p ∈ A, ∃ q ∈ A, Real.sqrt n / 5 < |a * (p 0 - q 0) + b * (p 1 - q 1)|) →
    (∀ B ⊆ A, Collinear ℝ (B : Set ℝ²) → 25 * B.card < 19 * n) →
    (∀ B ⊆ A, ∀ a b r : ℝ, 0 < r → r ≤ n →
      (∀ p ∈ B, (p 0 - a) ^ 2 + (p 1 - b) ^ 2 = r ^ 2) → 100 * B.card < 99 * n) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  filter_upwards [h1, h2] with n g1 g2 A hcard hsep hunit _ hdense hwin hgap hclose hwide hline hcirc
  by_contra hlt
  obtain ⟨p, hp, q, hq, hpq, hs⟩ := hclose
  have hne : A.offDiag.Nonempty := ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩⟩
  obtain ⟨⟨u, v⟩, huv, hmin⟩ := A.offDiag.exists_min_image (fun z => dist z.1 z.2) hne
  obtain ⟨hu, hv, huv'⟩ := Finset.mem_offDiag.mp huv
  have hm : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist u v ≤ dist p q := fun p hp q hq hpq =>
    hmin (p, q) (Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩)
  refine hlt (g2 A hcard hsep hunit hdense hwin hgap
    ⟨u, hu, v, hv, huv', hm, (hm p hp q hq hpq).trans hs, ?_⟩ hwide hline hcirc)
  by_contra hcon
  exact hlt (g1 A hcard hsep ⟨u, hu, v, hv, huv', hm, not_lt.mp hcon⟩)

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
