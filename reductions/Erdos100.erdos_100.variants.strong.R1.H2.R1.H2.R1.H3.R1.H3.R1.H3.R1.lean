import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
Sub-reduction of Erdos100.erdos_100.variants.strong.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3:

* H1: Universal and symmetric diametral-endpoint circle and ball sparsity for distance-separated
  sets with no unit distances.
* H2: Diametral coordinate frame, parabolic lens bounds, and off-axis bulk lower bound
  derived from the thin-strip exclusion hypothesis.
* H3: The remaining narrow-band core equipped with universal ball sparsity, symmetric
  diametral-endpoint ball sparsity, and interior off-axis point density.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

open Erdos100
open scoped EuclideanGeometry

/-- Symmetric v-sparsity and universal circle/ball sparsity around every point of A. -/
def H1 : Prop :=
  ∀ A : Finset ℝ², 2 ≤ A.card →
    Erdos100.DistancesSeparated A →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
    ∀ u ∈ A, ∀ v ∈ A, u ≠ v → dist u v = Metric.diam (A : Set ℝ²) →
    (∀ r : ℝ, 0 ≤ r →
      (A.filter (fun z => dist v z = r)).card ≤ 2 * (Nat.floor r + 1)) ∧
    (∀ R : ℝ, 0 ≤ R →
      (A.filter (fun z => dist v z ≤ R)).card ≤ 2 * (Nat.floor R + 1) ^ 2) ∧
    (∀ p ∈ A, ∀ r : ℝ, 0 ≤ r →
      (A.filter (fun z => dist p z = r)).card ≤ 4 * (Nat.floor r + 1)) ∧
    (∀ p ∈ A, ∀ R : ℝ, 0 ≤ R →
      (A.filter (fun z => dist p z ≤ R)).card ≤ 4 * (Nat.floor R + 1) ^ 2)

/-- Diametral coordinate frame, parabolic lens inequalities, and off-axis bulk lower bound. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 / 4 →
    ∀ n : ℕ, 2 ≤ n → ∀ A : Finset ℝ²,
      A.card = n → Erdos100.DistancesSeparated A →
      ∀ u ∈ A, ∀ v ∈ A, u ≠ v → dist u v = Metric.diam (A : Set ℝ²) →
      (∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A,
        (1 - ε / 3) * n + 1 ≤ (S.card : ℝ) →
        ∃ p ∈ S, ∃ q ∈ S, Real.sqrt (ε / 3) < |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1|) →
      let px : ℝ² → ℝ := fun z =>
        ((z 0 - u 0) * (v 0 - u 0) + (z 1 - u 1) * (v 1 - u 1)) / dist u v
      let py : ℝ² → ℝ := fun z =>
        ((z 0 - u 0) * (-(v 1 - u 1)) + (z 1 - u 1) * (v 0 - u 0)) / dist u v
      (∀ z ∈ A, 0 ≤ px z ∧ px z ≤ dist u v ∧
        px z ^ 2 + py z ^ 2 = dist u z ^ 2 ∧
        (dist u v - px z) ^ 2 + py z ^ 2 = dist v z ^ 2 ∧
        py z ^ 2 ≤ 2 * dist u v * px z ∧
        py z ^ 2 ≤ 2 * dist u v * (dist u v - px z) ∧
        |py z| ≤ Real.sqrt 3 / 2 * dist u v) ∧
      (ε / 3) * (n : ℝ) - 1 <
        ((A.filter (fun z => (1 / 2) * Real.sqrt (ε / 3) < |py z|)).card : ℝ)

/-- Refined narrow-band core incorporating universal ball sparsity, symmetric
diametral-endpoint ball sparsity, and interior off-axis point density. -/
def H3 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 / 4 →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → Erdos100.DistancesSeparated A →
      ¬ Collinear ℝ (A : Set ℝ²) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
      { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
      ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) < (1 - ε) * n →
      (∀ L : Finset ℝ², L ⊆ A → L.Nonempty → Collinear ℝ (L : Set ℝ²) →
        (L.card : ℝ) < (1 - ε) * n + 1) →
      (1 - 2 * ε) * n < Metric.diam (A : Set ℝ²) →
      (1 / 20 : ℝ) * Real.sqrt n <
        ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) →
      (∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A,
        (1 - ε / 3) * n + 1 ≤ (S.card : ℝ) →
        ∃ p ∈ S, ∃ q ∈ S, Real.sqrt (ε / 3) < |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1|) →
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 < dist p q) →
      ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) <
        Metric.diam (A : Set ℝ²) →
      (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ dist u v = Metric.diam (A : Set ℝ²) ∧
        (∀ r : ℝ, 0 ≤ r →
          (A.filter (fun z => dist u z = r)).card ≤ 2 * (Nat.floor r + 1)) ∧
        (∀ R : ℝ, 0 ≤ R →
          (A.filter (fun z => dist u z ≤ R)).card ≤ 2 * (Nat.floor R + 1) ^ 2) ∧
        (∀ R : ℝ, 0 ≤ R →
          (A.filter (fun z => dist v z ≤ R)).card ≤ 2 * (Nat.floor R + 1) ^ 2) ∧
        (∀ p ∈ A, ∀ R : ℝ, 0 ≤ R →
          (A.filter (fun z => dist p z ≤ R)).card ≤ 4 * (Nat.floor R + 1) ^ 2) ∧
        (ε / 8) * (n : ℝ) ≤
          ((A.filter (fun z =>
            (1 / 2) * Real.sqrt (ε / 3) <
              |((z 0 - u 0) * (-(v 1 - u 1)) + (z 1 - u 1) * (v 0 - u 0)) / dist u v| ∧
            (1 / 6) * Real.sqrt (ε * n) < dist u z ∧
            (1 / 6) * Real.sqrt (ε * n) < dist v z)).card : ℝ)) →
      (1 - ε) * n ≤ Metric.diam (A : Set ℝ²)

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 ε hε hε4
  filter_upwards [h3 ε hε hε4, Filter.eventually_ge_atTop (max 2 (Nat.ceil (10000 / ε)))]
    with n hn3 hnN A hcard hsep hcol hunit hk_lt_n1 hk_lt hL hdiam hk_gt hstrip hgt1 hk_diam huv
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hnN
  have hA2 : 2 ≤ A.card := by omega
  have hceil : Nat.ceil (10000 / ε) ≤ n := le_trans (le_max_right _ _) hnN
  have hεn_ge : (10000 : ℝ) ≤ ε * (n : ℝ) := by
    have h1' : 10000 / ε ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp h1'
  obtain ⟨u, hu, v, hv, huv_ne, huv_diam, hu_circ, hu_ball⟩ := huv
  obtain ⟨_, hv_ball, _, hp_ball⟩ := h1 A hA2 hsep hunit u hu v hv huv_ne huv_diam
  obtain ⟨_, hoff⟩ := h2 ε hε hε4 n hn2 A hcard hsep u hu v hv huv_ne huv_diam hstrip
  set py : ℝ² → ℝ := fun z =>
    ((z 0 - u 0) * (-(v 1 - u 1)) + (z 1 - u 1) * (v 0 - u 0)) / dist u v
  set R : ℝ := (1 / 6) * Real.sqrt (ε * (n : ℝ))
  have hR_nonneg : 0 ≤ R := by positivity
  set Aoff := A.filter (fun z => (1 / 2) * Real.sqrt (ε / 3) < |py z|)
  set Bu := A.filter (fun z => dist u z ≤ R)
  set Bv := A.filter (fun z => dist v z ≤ R)
  set Aint := A.filter (fun z => (1 / 2) * Real.sqrt (ε / 3) < |py z| ∧
    R < dist u z ∧ R < dist v z)
  have hsub : Aoff ⊆ Aint ∪ (Bu ∪ Bv) := by
    intro z hz
    obtain ⟨hzA, hzpy⟩ := Finset.mem_filter.mp hz
    by_cases hzu : dist u z ≤ R
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzA, hzu⟩))
    · by_cases hzv : dist v z ≤ R
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzA, hzv⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hzA, hzpy, lt_of_not_ge hzu, lt_of_not_ge hzv⟩)
  have hcard_le : Aoff.card ≤ Aint.card + Bu.card + Bv.card := by
    have h1' := Finset.card_le_card hsub
    have h2' := Finset.card_union_le Aint (Bu ∪ Bv)
    have h3' := Finset.card_union_le Bu Bv
    omega
  have hBu_le : (Bu.card : ℝ) ≤ 2 * (R + 1) ^ 2 := by
    have hnat : (Bu.card : ℝ) ≤ ((2 * (Nat.floor R + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hu_ball R hR_nonneg
    have hfl : (Nat.floor R : ℝ) + 1 ≤ R + 1 := by
      linarith [Nat.floor_le hR_nonneg]
    have hfl_nonneg : (0 : ℝ) ≤ (Nat.floor R : ℝ) + 1 := by positivity
    have hsq : ((Nat.floor R : ℝ) + 1) ^ 2 ≤ (R + 1) ^ 2 := by nlinarith
    push_cast at hnat
    linarith
  have hBv_le : (Bv.card : ℝ) ≤ 2 * (R + 1) ^ 2 := by
    have hnat : (Bv.card : ℝ) ≤ ((2 * (Nat.floor R + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hv_ball R hR_nonneg
    have hfl : (Nat.floor R : ℝ) + 1 ≤ R + 1 := by
      linarith [Nat.floor_le hR_nonneg]
    have hfl_nonneg : (0 : ℝ) ≤ (Nat.floor R : ℝ) + 1 := by positivity
    have hsq : ((Nat.floor R : ℝ) + 1) ^ 2 ≤ (R + 1) ^ 2 := by nlinarith
    push_cast at hnat
    linarith
  have hsq_ge : (100 : ℝ) ≤ Real.sqrt (ε * (n : ℝ)) := by
    rw [show (100 : ℝ) = Real.sqrt 10000 by norm_num]
    exact Real.sqrt_le_sqrt hεn_ge
  have hsq : Real.sqrt (ε * (n : ℝ)) ^ 2 = ε * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hR_sq : (R + 1) ^ 2 = (1 / 36 : ℝ) * (ε * (n : ℝ)) + (1 / 3 : ℝ) * Real.sqrt (ε * (n : ℝ)) + 1 := by
    simp only [R]
    nlinarith
  have hsqrt_le : Real.sqrt (ε * (n : ℝ)) ≤ (1 / 100 : ℝ) * (ε * (n : ℝ)) := by
    nlinarith [hsq, hsq_ge]
  have hball_sum : (Bu.card : ℝ) + (Bv.card : ℝ) ≤ (1 / 7 : ℝ) * (ε * (n : ℝ)) := by
    linarith
  have hAint_ge : (ε / 8) * (n : ℝ) ≤ (Aint.card : ℝ) := by
    have hcard_real : (Aoff.card : ℝ) ≤ (Aint.card : ℝ) + (Bu.card : ℝ) + (Bv.card : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  exact hn3 A hcard hsep hcol hunit hk_lt_n1 hk_lt hL hdiam hk_gt hstrip hgt1 hk_diam
    ⟨u, hu, v, hv, huv_ne, huv_diam, hu_circ, hu_ball, hv_ball, hp_ball, hAint_ge⟩

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
