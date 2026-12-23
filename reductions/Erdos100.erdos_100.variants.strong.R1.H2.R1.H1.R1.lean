import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of Erdos100.erdos_100.variants.strong.R1.H2.R1.H1 (the linear diameter bound
for distance-separated planar point sets):

* `H1`: Elementary bounds: the number of distinct positive distances is at most the diameter,
  and collinear distance-separated sets have diameter at least `card - 1`.
* `H2`: Kanold's two-circle separation inequality: for any distinct `p, q ∈ A`,
  `(A.card : ℝ) - 2 ≤ 2 * k * (2 * dist p q + 1)`, where `k` is the number of distinct
  positive distances in `A`.
* `H3`: The sharpened linear-diameter core restricted to non-collinear sets with sparse
  spectrum (`k < n / 16`) and large minimum pairwise separation (`n ≤ 8 * k * dist p q`).
-/

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1

open Erdos100
open scoped EuclideanGeometry

def H1 : Prop :=
  (∀ A : Finset ℝ², Erdos100.DistancesSeparated A →
    ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) ≤
      Metric.diam (A : Set ℝ²)) ∧
  (∀ A : Finset ℝ², Erdos100.DistancesSeparated A →
    Collinear ℝ (A : Set ℝ²) → A.Nonempty →
    (A.card : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²))

def H2 : Prop :=
  ∀ A : Finset ℝ², Erdos100.DistancesSeparated A →
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    (A.card : ℝ) - 2 ≤
      2 * ({ d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v }.ncard : ℝ) *
        (2 * dist p q + 1)

def H3 : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    ¬ Collinear ℝ (A : Set ℝ²) →
    ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) < (1 / 16 : ℝ) * n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (n : ℝ) ≤ 8 * ({ d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v }.ncard : ℝ) * dist p q) →
    C * n < Metric.diam (A : Set ℝ²)

theorem main : H1 → H2 → H3 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨h1_dist, h1_line⟩ := h1
  obtain ⟨C, hC, h3ev⟩ := h3
  refine ⟨min C (1 / 32 : ℝ), lt_min hC (by norm_num), ?_⟩
  filter_upwards [h3ev, Filter.eventually_ge_atTop 16] with n h3n hn16 A hcard hsep
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  by_cases hcol : Collinear ℝ (A : Set ℝ²)
  · have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hline := h1_line A hsep hcol hne
    rw [hcard] at hline
    have hmul : min C (1 / 32 : ℝ) * (n : ℝ) ≤ (1 / 32 : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    linarith
  · by_cases hlt :
        ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) < (1 / 16 : ℝ) * n
    · have hpair : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
          (n : ℝ) ≤
            8 * ({ d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v }.ncard : ℝ) * dist p q := by
        intro p hp q hq hpq
        set k : ℝ := ({ d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v }.ncard : ℝ)
        have hk := h2 A hsep p hp q hq hpq
        rw [hcard] at hk
        have hkd_nonneg : 0 ≤ k * dist p q := mul_nonneg (Nat.cast_nonneg _) dist_nonneg
        have hexp : 2 * k * (2 * dist p q + 1) = 4 * (k * dist p q) + 2 * k := by ring
        rw [hexp] at hk
        linarith
      have hdiam := h3n A hcard hsep hcol hlt hpair
      have hmul : min C (1 / 32 : ℝ) * (n : ℝ) ≤ C * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      linarith
    · have hge : (1 / 16 : ℝ) * n ≤
          ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) :=
        not_lt.mp hlt
      have hle := h1_dist A hsep
      have hmul : min C (1 / 32 : ℝ) * (n : ℝ) ≤ (1 / 32 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      linarith

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1
