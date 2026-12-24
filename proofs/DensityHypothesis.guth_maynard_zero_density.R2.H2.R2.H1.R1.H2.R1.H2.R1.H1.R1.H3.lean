import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Residue bound: `|M(1)| <= 2 T^(1/100) <= 2 W` with `W = T^(1/4)`, `|Gamma(1 - z)| <= 2 / T`
from `Gamma(s + 1) = s Gamma(s)` and `|s| >= Im = gamma > T`, and `|Y^(1 - z)| <= Y = W^2`.
The product is at most `4 / W <= 1/30` once `T >= 2^28`.
-/

namespace OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H3

open Complex Set MeasureTheory

theorem norm_Gamma_le {w : ℂ} (hw : 0 < w.re) : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos hx0]
  simp

theorem Gamma_le_two {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 2 := by
  have ha : 0 ≤ (2 - x) / (3 / 2) := by apply div_nonneg <;> linarith
  have hb : 0 ≤ (x - 1 / 2) / (3 / 2) := by apply div_nonneg <;> linarith
  have hc := Real.convexOn_Gamma.2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) ha hb (by ring)
  simp only [smul_eq_mul] at hc
  have e : (2 - x) / (3 / 2) * (1 / 2 : ℝ) + (x - 1 / 2) / (3 / 2) * (2 : ℝ) = x := by
    ring
  rw [e] at hc
  have hG2 : Real.Gamma 2 = 1 := Real.Gamma_two
  have hpi : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  rw [Real.Gamma_one_half_eq, hG2] at hc
  calc Real.Gamma x ≤ (2 - x) / (3 / 2) * Real.sqrt Real.pi + (x - 1 / 2) / (3 / 2) * 1 := hc
    _ ≤ (2 - x) / (3 / 2) * 2 + (x - 1 / 2) / (3 / 2) * 2 := by gcongr; norm_num
    _ = 2 := by ring

end OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H3

open OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H3 in
theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro q hq hq7
  refine ⟨28, fun k hk z hqz hz1 hlo hhi => ?_⟩
  have hqR : (1 / 2 : ℝ) < (q : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hq
    push_cast at this
    linarith
  have hT1 : (2 : ℝ) ^ 28 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hTpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hTone : (1 : ℝ) ≤ (2 : ℝ) ^ k := le_trans (by norm_num) hT1
  have hWpos : (0 : ℝ) < ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hTpos _
  have hW128 : (128 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) hT1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h28 : ((2 : ℝ) ^ 28) ^ (1 / 4 : ℝ) = 128 := by
      rw [show ((2 : ℝ) ^ 28) = (128 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have keyY : ∀ T : ℝ, 0 ≤ T → T ^ (1 / 2 : ℝ) = (T ^ (1 / 4 : ℝ)) ^ 2 := fun T hT => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
    norm_num
  have keyT : ∀ T : ℝ, 0 ≤ T → T = (T ^ (1 / 4 : ℝ)) ^ 4 := fun T hT => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
    norm_num
  have hYW : ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) = (((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ 2 := keyY _ hTpos.le
  have hTW : (2 : ℝ) ^ k = (((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ 4 := keyT _ hTpos.le
  have hX : ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hTone (by norm_num)
  have hM : ‖∑ d ∈ Finset.Icc 1 ⌊2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)⌋₊,
      (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 : ℂ))‖ ≤
      2 * ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ d ∈ Finset.Icc 1 ⌊2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)⌋₊,
        ‖(ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 : ℂ))‖ ≤ 1 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [norm_mul, Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
      have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hdinv : ((d : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd1)
      calc _ ≤ 1 * 1 := mul_le_mul hmu hdinv (by positivity) zero_le_one
        _ = 1 := one_mul 1
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ))
    linarith
  have hsim : (1 - z).im = -z.im := by simp
  have hs0 : (1 - z) ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [hsim] at h'
    simp at h'
    linarith
  have hG1 : ‖Complex.Gamma ((1 - z) + 1)‖ ≤ 2 := by
    have hre : ((1 - z) + 1).re = 2 - z.re := by simp; ring
    refine (norm_Gamma_le (by rw [hre]; linarith)).trans ?_
    rw [hre]
    exact Gamma_le_two (by linarith) (by linarith)
  have hsn : (2 : ℝ) ^ k < ‖1 - z‖ := by
    have := Complex.abs_im_le_norm (1 - z)
    rw [hsim, abs_neg, abs_of_pos (lt_trans hTpos hlo)] at this
    linarith
  have hGs : ‖Complex.Gamma (1 - z)‖ * (2 : ℝ) ^ k ≤ 2 := by
    rw [Complex.Gamma_add_one (1 - z) hs0, norm_mul] at hG1
    nlinarith [norm_nonneg (Complex.Gamma (1 - z))]
  have hGs' : ‖Complex.Gamma (1 - z)‖ ≤ 2 / (((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [le_div_iff₀ (by positivity), ← hTW]
    exact hGs
  have hYc : ‖((((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ (1 - z)‖ ≤
      (((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (Real.rpow_pos_of_pos hTpos _)]
    have hre : (1 - z).re = 1 - z.re := by simp
    rw [hre, hYW]
    have hW1 : (1 : ℝ) ≤ (((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
    calc ((((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ 2) ^ (1 - z.re)
        ≤ ((((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
      _ = (((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ 2 := Real.rpow_one _
  rw [norm_mul, norm_mul]
  calc _ ≤ (2 * ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) * (2 / (((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ 4) *
        (((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
    _ = 4 / ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) := by field_simp; ring
    _ ≤ 1 / 30 := by
        rw [div_le_div_iff₀ hWpos (by norm_num)]
        linarith
