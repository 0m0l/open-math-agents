import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean (via LTS Wiki)
-- This step has word for word the same statement as step Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3,
-- which is already proved on main. The proof below is that proof, with only the target name changed.

-- Lower bound |L(2 + i t, χ)| ≥ 1/2 from L(s, χ) · L(s, χ μ) = 1 and
-- |L(s, χ μ)| ≤ ζ(2) = π² / 6 < 2.

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

open Complex LSeries

lemma norm_LSeries_le_zeta_two (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (s : ℂ) (hs : s.re = 2) :
    ‖LSeries f s‖ ≤ Real.pi ^ 2 / 6 := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  have hsum : Summable (fun n => ‖LSeries.term f s n‖) :=
    (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hf n) hs1).norm
  have hterm : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq, hs]
    split_ifs with hn
    · subst hn; simp
    · have hpos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by
        have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        positivity
      rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 by exact_mod_cast Real.rpow_natCast (n : ℝ) 2] at hpos ⊢
      exact div_le_div_of_nonneg_right (hf n) hpos.le
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := hsum.tsum_le_tsum hterm hasSum_zeta_two.summable
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

lemma half_le_of_mul_eq_one {a b : ℂ} (h : a * b = 1) (hb : ‖b‖ ≤ Real.pi ^ 2 / 6) :
    1 / 2 ≤ ‖a‖ := by
  have hn := congrArg norm h
  rw [norm_mul, norm_one] at hn
  have hpi : Real.pi ^ 2 / 6 < 2 := by
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  by_contra hlt
  push Not at hlt
  have : ‖a‖ * ‖b‖ < 1 := by
    calc ‖a‖ * ‖b‖ ≤ ‖a‖ * 2 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < 1 := by linarith
  linarith

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

open Complex LSeries

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro d _ χ t
  have hre : ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp
  have hs : 1 < ((2 : ℂ) + (t : ℂ) * Complex.I).re := by rw [hre]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  refine OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.half_le_of_mul_eq_one
    (DirichletCharacter.LSeries.mul_mu_eq_one χ hs)
    (OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.norm_LSeries_le_zeta_two _ (fun n => ?_) _ hre)
  simp only [Pi.mul_apply, norm_mul]
  refine mul_le_one₀ (χ.norm_le_one n) (norm_nonneg _) ?_
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
