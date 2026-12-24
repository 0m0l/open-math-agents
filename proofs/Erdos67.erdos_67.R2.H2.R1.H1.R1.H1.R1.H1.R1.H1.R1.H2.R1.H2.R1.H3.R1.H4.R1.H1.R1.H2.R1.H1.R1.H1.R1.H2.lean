import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

open scoped BigOperators ArithmeticFunction.Moebius
open Complex MeasureTheory Filter Metric Set Topology

private lemma norm_zeta_inv_le {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    ‖riemannZeta (1 + (δ : ℂ) + Complex.I * (τ : ℂ))‖⁻¹ ≤ 1 + 1 / δ := by
  set s : ℂ := 1 + (δ : ℂ) + Complex.I * (τ : ℂ)
  have hs_re : 1 < s.re := by simp [s, hδ]
  have hmul : riemannZeta s * LSeries (fun n => ((μ n : ℤ) : ℂ)) s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs_re]
    exact LSeries_one_mul_Lseries_moebius hs_re
  have hinv : ‖riemannZeta s‖⁻¹ = ‖LSeries (fun n => ((μ n : ℤ) : ℂ)) s‖ := by
    have h1 := congr_arg norm hmul
    rw [norm_mul, norm_one] at h1
    exact (eq_inv_of_mul_eq_one_right h1).symm
  rw [hinv]
  have hs_sum : Summable (LSeries.term (fun n => ((μ n : ℤ) : ℂ)) s) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs_re
  have hp_sum : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + δ))) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)
  have hle_tsum : ‖LSeries (fun n => ((μ n : ℤ) : ℂ)) s‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ)) := by
    calc ‖∑' n : ℕ, LSeries.term (fun n => ((μ n : ℤ) : ℂ)) s n‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun n => ((μ n : ℤ) : ℂ)) s n‖ := norm_tsum_le_tsum_norm hs_sum.norm
      _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ)) := by
          refine Summable.tsum_le_tsum (fun n => ?_) hs_sum.norm hp_sum
          by_cases hn : n = 0
          · simp [LSeries.term, hn]; positivity
          · simp only [LSeries.term, if_neg hn, norm_div]
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
            have hμ : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
            have hnp : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ (1 + δ) := by
              rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
              simp [s]
            rw [hnp, Real.rpow_neg hn_pos.le, ← one_div]
            exact div_le_div_of_nonneg_right hμ (Real.rpow_nonneg hn_pos.le _)
  have hzeta_bound : ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ)) ≤ 1 + 1 / δ := by
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-(1 + δ))) (Set.Ici 1) := by
      intro a ha b hb hab
      exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp ha]) hab (by linarith)
    have hint : IntegrableOn (fun x : ℝ => x ^ (-(1 + δ))) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have htsum_shift : ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ)) =
        1 + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-(1 + δ)) := by
      have hp1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ))) :=
        hp_sum.comp_injective Nat.succ_injective
      rw [hp_sum.tsum_eq_zero_add, hp1.tsum_eq_zero_add]
      have h0 : ((0 : ℕ) : ℝ) ^ (-(1 + δ)) = 0 := by
        rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
      have h1 : ((0 + 1 : ℕ) : ℝ) ^ (-(1 + δ)) = 1 := by
        simp [Real.one_rpow]
      rw [h0, h1, zero_add]
    rw [htsum_shift]
    have hstep : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-(1 + δ)) ≤
        ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-(1 + δ)) := by
      intro k
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h1 : ((k + 2 : ℕ) : ℝ) ^ (-(1 + δ)) =
          ∫ _ in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), ((k + 2 : ℕ) : ℝ) ^ (-(1 + δ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [h1]
      have hint_k : IntervalIntegrable (fun x : ℝ => x ^ (-(1 + δ))) volume
          ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hk_le).mpr
          (hint.mono_set fun x hx => by rw [Set.mem_Ioc] at hx; rw [Set.mem_Ioi]; linarith [hk1])
      refine intervalIntegral.integral_mono_on hk_le intervalIntegrable_const hint_k fun x hx => ?_
      exact hanti (Set.mem_Ici.mpr (by linarith [hx.1, hk1]))
        (Set.mem_Ici.mpr (by linarith [hk1, hk_le])) hx.2
    have hsum_int : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-(1 + δ)) ≤
        ∫ x in Set.Ioi (1 : ℝ), x ^ (-(1 + δ)) := by
      have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (-(1 + δ)) ≤
          ∫ x in Set.Ioi (1 : ℝ), x ^ (-(1 + δ)) := by
        intro N
        calc ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (-(1 + δ))
            ≤ ∑ k ∈ Finset.range N, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-(1 + δ)) :=
              Finset.sum_le_sum fun k _ => hstep k
          _ = ∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-(1 + δ)) := by
              have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => ((k + 1 : ℕ) : ℝ))
                (f := fun x : ℝ => x ^ (-(1 + δ))) (n := N) fun k _ => by
                  have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
                  have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
                  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hk_le).mpr
                    (hint.mono_set fun x hx => by rw [Set.mem_Ioc] at hx; rw [Set.mem_Ioi]; linarith [hk1])
              exact h
          _ = ∫ x in Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), x ^ (-(1 + δ)) := by
              rw [intervalIntegral.integral_of_le (by exact_mod_cast Nat.succ_pos N)]; simp
          _ ≤ ∫ x in Set.Ioi (1 : ℝ), x ^ (-(1 + δ)) := by
              refine setIntegral_mono_set hint
                (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
                  Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _)
                (Eventually.of_forall fun x hx => hx.1)
      exact (hp_sum.comp_injective (add_left_injective 2)).tsum_le_of_sum_range_le hpart
    have hint_val : ∫ x in Set.Ioi (1 : ℝ), x ^ (-(1 + δ)) = 1 / δ := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
      rw [Real.one_rpow]; ring
    linarith
  exact hle_tsum.trans hzeta_bound


theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  fun δ τ hδ => norm_zeta_inv_le hδ τ
