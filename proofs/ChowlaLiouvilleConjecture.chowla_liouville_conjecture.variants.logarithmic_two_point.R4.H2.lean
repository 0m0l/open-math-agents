import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R4
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Module

open Asymptotics Filter Finset Topology

private noncomputable def mean (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Icc 1 n, f i) / (n : ℝ)

private noncomputable def weight (i : ℕ) : ℝ := ((i : ℝ) + 2)⁻¹

private theorem sum_shift (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, f (i + 1) = ∑ i ∈ Icc 1 n, f i := by
  simpa only [Nat.zero_add, Ico_add_one_right_eq_Icc, ← range_eq_Ico] using
    (sum_Ico_add' f 0 n (c := 1))

private theorem summation_by_parts (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Icc 1 n, f i / (i : ℝ) =
      mean f n + ∑ i ∈ range (n - 1), mean f (i + 1) * weight i := by
  have h := sum_range_by_parts (fun i : ℕ => ((i : ℝ) + 1)⁻¹)
    (fun i => f (i + 1)) n
  simp only [smul_eq_mul] at h
  have he : (↑(n - 1) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hn
  have hterm (i : ℕ) :
      (((↑(i + 1) : ℝ) + 1)⁻¹ - ((i : ℝ) + 1)⁻¹) *
        (∑ j ∈ range (i + 1), f (j + 1)) = -(mean f (i + 1) * weight i) := by
    rw [sum_shift]
    simp only [mean, weight, Nat.cast_add, Nat.cast_one]
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have hi2 : (i : ℝ) + 2 ≠ 0 := by positivity
    rw [show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring]
    field_simp
    ring
  calc
    ∑ i ∈ Icc 1 n, f i / (i : ℝ) =
        ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ * f (i + 1) := by
      rw [← sum_shift]
      simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_comm]
    _ = _ := by
      rw [h, he, sum_shift]
      simp_rw [hterm, sum_neg_distrib]
      simp only [mean, div_eq_mul_inv, mul_comm, sub_neg_eq_add]

private theorem harmonic_weight (n : ℕ) :
    (∑ i ∈ range n, weight i) = (harmonic (n + 1) : ℝ) - 1 := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [sum_range_succ']
  norm_num [weight, Nat.cast_add, add_assoc]

private theorem log_tends : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R4.H2 := by
  intro f hf
  have hmean : mean f =o[atTop] (fun _ : ℕ => (1 : ℝ)) := (isLittleO_one_iff ℝ).2 hf
  have hsmall : (fun i : ℕ => mean f (i + 1) * weight i) =o[atTop] weight := by
    simpa [Function.comp_def] using
      (hmean.comp_tendsto (tendsto_add_atTop_nat 1)).mul_isBigO (isBigO_refl weight atTop)
  have hweight : ∀ n : ℕ, 0 ≤ weight n := by intro n; unfold weight; positivity
  have htotal : Tendsto (fun n : ℕ => ∑ i ∈ range n, weight i) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => Real.log (↑(n + 2) : ℝ) - 1) ?_ ?_
    · intro n
      rw [harmonic_weight]
      gcongr
      exact log_add_one_le_harmonic (n + 1)
    · simpa [Function.comp_def, sub_eq_add_neg] using
        (tendsto_atTop_add_const_right atTop (-1 : ℝ)
          (log_tends.comp (tendsto_add_atTop_nat 2)))
  have hsum : (fun n : ℕ => ∑ i ∈ range (n - 1), mean f (i + 1) * weight i)
      =o[atTop] (fun n : ℕ => ∑ i ∈ range (n - 1), weight i) :=
    (hsmall.sum_range hweight htotal).comp_tendsto (tendsto_sub_atTop_nat 1)
  have hbound : (fun n : ℕ => ∑ i ∈ range (n - 1), weight i)
      =O[atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hpos : 0 ≤ ∑ i ∈ range (n - 1), weight i := sum_nonneg (fun i _ => hweight i)
    rw [Real.norm_of_nonneg hpos, harmonic_weight, Nat.sub_add_cancel hn]
    linarith only [harmonic_le_one_add_log n]
  have hconst : (fun _ : ℕ => (1 : ℝ)) =O[atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [log_tends.eventually_ge_atTop (1 : ℝ)] with n hn
    simpa using hn
  have hlogsum : (fun n : ℕ => ∑ i ∈ Icc 1 n, f i / (i : ℝ))
      =o[atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
    refine ((hmean.trans_isBigO hconst).add (hsum.trans_isBigO hbound)).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (summation_by_parts f hn).symm
  exact hlogsum.tendsto_div_nhds_zero
