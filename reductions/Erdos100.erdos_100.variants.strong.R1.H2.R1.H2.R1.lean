import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos100.erdos_100.variants.strong.R1.H2.R1.H2.

Discharges two additional structural configurations toward (1 - ε) * n ≤ Metric.diam A
and normalizes the constant parameters to 0 < C < 1 and 0 < ε < 1:

* H1 discharges sets with at least (1 - ε) * n distinct positive pairwise distances;
* H2 discharges sets containing a collinear subset of size at least (1 - ε) * n + 1;
* H3 is the remaining core with 0 < C < 1, 0 < ε < 1, fewer than (1 - ε) * n distinct
  positive distances, and no collinear subset of size at least (1 - ε) * n + 1.

Remark: H3 (like the parent target) implies Erdos100.erdos_100 (parent H1) via scaling
by λ = (5 / 8) * n / diam A > 1 whenever diam A ≤ (1 / 2) * n, so H3 is as strong as
the asymptotic linear bound (1 - ε) * n ≤ diam A for all ε > 0.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1

open Erdos100
open scoped EuclideanGeometry

/-- Large distinct-distance count: at least (1 - ε) * n distinct positive distances implies
diameter at least (1 - ε) * n. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (1 - ε) * n ≤ ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) →
    (1 - ε) * n ≤ Metric.diam (A : Set ℝ²)

/-- Large collinear subset: a collinear subset of size at least (1 - ε) * n + 1 implies
diameter at least (1 - ε) * n. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∃ L : Finset ℝ², L ⊆ A ∧ L.Nonempty ∧ Collinear ℝ (L : Set ℝ²) ∧
      (1 - ε) * n + 1 ≤ (L.card : ℝ)) →
    (1 - ε) * n ≤ Metric.diam (A : Set ℝ²)

/-- Core case: 0 < C < 1, 0 < ε < 1, non-collinear, no distance 1, fewer than (1 - ε) * n
distinct positive distances, and every collinear subset has fewer than (1 - ε) * n + 1 points. -/
def H3 : Prop :=
  ∀ C > (0 : ℝ), C < 1 → ∀ ε > (0 : ℝ), ε < 1 →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → Erdos100.DistancesSeparated A →
      ¬ Collinear ℝ (A : Set ℝ²) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
      { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
      ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) < (1 - ε) * n →
      (∀ L : Finset ℝ², L ⊆ A → L.Nonempty → Collinear ℝ (L : Set ℝ²) →
        (L.card : ℝ) < (1 - ε) * n + 1) →
      C * n < Metric.diam (A : Set ℝ²) →
      (1 - ε) * n ≤ Metric.diam (A : Set ℝ²)

theorem main : H1 → H2 → H3 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1.H2 := by
  intro h1 h2 h3 C hC ε hε
  by_cases hε1 : ε < 1
  · by_cases hC1 : C < 1
    · filter_upwards [h1 ε hε, h2 ε hε, h3 C hC hC1 ε hε hε1]
        with n hn1 hn2 hn3 A hcard hsep hcol hunit hncard hdiam
      by_cases hdist :
          (1 - ε) * n ≤ ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ)
      · exact hn1 A hcard hsep hdist
      · by_cases hsub : ∃ L : Finset ℝ², L ⊆ A ∧ L.Nonempty ∧ Collinear ℝ (L : Set ℝ²) ∧
            (1 - ε) * n + 1 ≤ (L.card : ℝ)
        · exact hn2 A hcard hsep hsub
        · push_neg at hdist hsub
          exact hn3 A hcard hsep hcol hunit hncard hdist hsub hdiam
    · have hCge : (1 : ℝ) ≤ C := le_of_not_gt hC1
      filter_upwards with n A _ _ _ _ _ hdiam
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hle1 : (1 - ε) * (n : ℝ) ≤ (n : ℝ) := by nlinarith
      have hle2 : (n : ℝ) ≤ C * (n : ℝ) := by nlinarith
      linarith
  · have hεge : (1 : ℝ) ≤ ε := le_of_not_gt hε1
    filter_upwards with n A _ _ _ _ _ _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnonneg : (0 : ℝ) ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
    have hle : (1 - ε) * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hn0
    linarith

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1
