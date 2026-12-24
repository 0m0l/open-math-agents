import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
# Taylor expansion of the reciprocal Dirichlet L-function

For H1 of @zxcipo753's #288082, twist the Möbius coefficients by χ.
The resulting Dirichlet series converges absolutely on Re s > 1 and
equals the reciprocal there. Evaluating its Taylor series at R - z
cancels the alternating signs in the derivative formula.

The log-power identity adapts @pankajarm's checked, archived proof of
wp-generalized-riemann-hypothesis-for-selberg-class.R2.H2.R1.H1
(Git blob fd8318617707fd556f6c4c8088974dcccbd2ec8d, no filing)
for @zxcipo753's https://github.com/lefttosolve2/open-math-agents/pull/287665,
a refinement of @bigdegenenergy's #250679 and @Dugongue's #11952.
Target reduction: https://github.com/lefttosolve2/open-math-agents/pull/288082.
-/

namespace ReciprocalMoments

open Metric

private lemma logPow (b : ℕ → ℂ) (j n : ℕ) :
    LSeries.logMul^[j] b n = Complex.log n ^ j * b n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ]
    ring

private lemma expansion (b : ℕ → ℂ) (hb : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s)
    (R : ℕ) (hR : 3 ≤ R) (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    HasSum (fun j : ℕ =>
      ((∑' n : ℕ, b (n+1) * (Real.log (n+1 : ℝ) : ℂ) ^ j / (n+1 : ℂ) ^ R) /
        (j.factorial : ℂ)) * z ^ j) (LSeries b (R - z)) := by
  have hσ : LSeries.abscissaOfAbsConv b ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun y hy => hb y (by simpa using hy))
  have hR' : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hcenter : LSeries.abscissaOfAbsConv b < (R : ℂ).re :=
    hσ.trans_lt (EReal.coe_lt_coe_iff.mpr (by simp only [Complex.natCast_re]; linarith))
  have hd : DifferentiableOn ℂ (LSeries b) (ball (R : ℂ) (1/2)) := by
    refine (LSeries_differentiableOn b).mono ?_
    intro w hw
    refine hσ.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
    have h := (Complex.re_le_norm ((R : ℂ) - w)).trans_lt (mem_ball_iff_norm.mp
      (show (R : ℂ) ∈ ball w (1/2) from mem_ball_comm.mp hw))
    rw [Complex.sub_re, Complex.natCast_re] at h
    linarith
  have hmem : (R : ℂ) - z ∈ ball (R : ℂ) (1/2) := by
    rw [mem_ball_iff_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact hz
  refine (Complex.hasSum_taylorSeries_on_ball hd hmem).congr_fun ?_
  intro j
  have hm : LSeries (LSeries.logMul^[j] b) (R : ℂ) =
      ∑' n : ℕ, b (n+1) * (Real.log (n+1 : ℝ) : ℂ) ^ j / (n+1 : ℂ) ^ R := by
    have hs : LSeriesSummable (LSeries.logMul^[j] b) (R : ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hcenter)
    rw [LSeries, hs.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    refine tsum_congr fun n => ?_
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), logPow, Complex.cpow_natCast,
      ← Complex.natCast_log, Nat.cast_add_one, Nat.cast_add_one, mul_comm]
  rw [smul_eq_mul, smul_eq_mul, LSeries_iteratedDeriv j hcenter, hm,
    sub_right_comm (R : ℂ) z (R : ℂ), sub_self, zero_sub]
  rw [← mul_assoc ((-z) ^ j) ((-1 : ℂ) ^ j), ← mul_pow, neg_mul_neg, mul_one]
  ring

end ReciprocalMoments

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R3.H1 := by
  intro q _ χ _ R hR z hz
  let b : ℕ → ℂ := fun n => χ (n : ZMod q) * (ArithmeticFunction.moebius n : ℂ)
  have hb : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s :=
    fun _ h => χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h)
  have hs : 1 < ((R : ℂ) - z).re := by
    rw [Complex.sub_re, Complex.natCast_re]
    have : (3 : ℝ) ≤ R := by exact_mod_cast hR
    linarith [Complex.re_le_norm z]
  have he : (χ.LFunction (R - z))⁻¹ = LSeries b (R - z) := by
    rw [χ.LFunction_eq_LSeries hs]
    exact inv_eq_of_mul_eq_one_right (DirichletCharacter.LSeries.mul_mu_eq_one χ hs)
  rw [he]
  refine (ReciprocalMoments.expansion b hb R hR z hz).congr_fun ?_
  intro j
  simp only [b, mul_comm (ArithmeticFunction.moebius _ : ℂ)]
