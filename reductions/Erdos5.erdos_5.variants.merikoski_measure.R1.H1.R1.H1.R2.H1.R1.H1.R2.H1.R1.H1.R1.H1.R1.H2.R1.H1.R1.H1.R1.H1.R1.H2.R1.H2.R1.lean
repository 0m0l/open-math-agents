import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the left-line bound. Write s = -1/2 + i t and G = gammaFactor chi.
- H1: Gamma-factor growth: |G'/G(s)| + |G'/G(1 - s)| <= C log(|t| + 2). This is a pure
  digamma estimate (Stirling) at the four abscissae -1/2, 1/2, 3/2, 5/2.
- H2: functional equation on Re s = -1/2: L'/L(s) + log d + G'/G(s) + G'/G(1 - s) is bounded.
  By the functional equation it equals -L'/L(1 - s), and Re(1 - s) = 3/2, so it is at most
  the sum of Lambda(n) n^(-3/2).
The main proof bounds the integrand pointwise by K y^(-1/2) log(d y) and integrates.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Filter Real Finset Function
open scoped Topology BigOperators Classical

-- Gamma-factor growth on the lines Re s = -1/2 and Re s = 3/2.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (χ : DirichletCharacter ℂ d) (t : ℝ),
    ‖logDeriv (DirichletCharacter.gammaFactor χ) (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ +
      ‖logDeriv (DirichletCharacter.gammaFactor χ) (1 - (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      C * Real.log (|t| + 2)

-- Functional equation for the logarithmic derivative on the line Re s = -1/2.
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 → ∀ t : ℝ,
      ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
            χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
          (Real.log (d : ℝ) : ℂ) +
          logDeriv (DirichletCharacter.gammaFactor χ) (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
          logDeriv (DirichletCharacter.gammaFactor χ)
            (1 - (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ B

lemma pointwise (X a g₁ g₂ : ℂ) (B C L₁ L₂ : ℝ) (hX : ‖X + a + g₁ + g₂‖ ≤ B)
    (ha : ‖a‖ ≤ L₁) (hg : ‖g₁‖ + ‖g₂‖ ≤ C * L₂) : ‖X‖ ≤ B + L₁ + C * L₂ := by
  have h : X = (X + a + g₁ + g₂) - a - g₁ - g₂ := by ring
  have h1 : ‖X‖ ≤ ‖X + a + g₁ + g₂‖ + ‖a‖ + ‖g₁‖ + ‖g₂‖ := by
    calc ‖X‖ = ‖(X + a + g₁ + g₂) - a - g₁ - g₂‖ := by rw [← h]
      _ ≤ ‖(X + a + g₁ + g₂) - a - g₁‖ + ‖g₂‖ := norm_sub_le _ _
      _ ≤ ‖(X + a + g₁ + g₂) - a‖ + ‖g₁‖ + ‖g₂‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖X + a + g₁ + g₂‖ + ‖a‖ + ‖g₁‖ + ‖g₂‖ := by gcongr; exact norm_sub_le _ _
  linarith

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨C, hC, hG⟩ ⟨B, hB, hF⟩
  refine ⟨4 * (B + 1 + C), by positivity, ?_⟩
  intro d hNZ hd χ hprim hreal y hy T hT2 hTy
  have hy0 : 0 < y := by linarith
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set Λy : ℝ := Real.log ((d : ℝ) * y) with hΛy
  have hdy : (6 : ℝ) ≤ (d : ℝ) * y := by nlinarith
  have hΛ1 : 1 ≤ Λy := by
    have h2 : Real.exp 1 ≤ (d : ℝ) * y := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((d : ℝ) * y) := Real.log_le_log (Real.exp_pos 1) h2
  have hlogd : Real.log (d : ℝ) ≤ Λy :=
    Real.log_le_log (by linarith) (by nlinarith)
  set K : ℝ := (B + 1 + C) * Λy with hK
  have hK0 : 0 ≤ K := by positivity
  -- pointwise bound on the logarithmic derivative
  have hpt : ∀ t : ℝ, |t| ≤ T →
      ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K := by
    intro t ht
    have h1 := pointwise _ _ _ _ B C (Real.log (d : ℝ)) (Real.log (|t| + 2))
      (hF d hd χ hprim hreal t) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))])
      (hG d χ t)
    have hlt : Real.log (|t| + 2) ≤ Λy :=
      Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
    calc _ ≤ B + Real.log (d : ℝ) + C * Real.log (|t| + 2) := h1
      _ ≤ B * Λy + 1 * Λy + C * Λy := by
          have : B ≤ B * Λy := le_mul_of_one_le_right hB.le hΛ1
          have : C * Real.log (|t| + 2) ≤ C * Λy := mul_le_mul_of_nonneg_left hlt hC.le
          linarith
      _ = K := by rw [hK]; ring
  -- bound on the integrand
  have hint : ∀ t ∈ Set.uIoc (-T) T,
      ‖-(deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
            χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          (y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K * y ^ (-1 / 2 : ℝ) * 2 := by
    intro t ht
    have htT : |t| ≤ T := by
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact abs_le.mpr ⟨ht.1.le, ht.2⟩
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    have hsn : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hsre] at this
      norm_num at this ⊢
      linarith
    have hspos : 0 < ‖s‖ := by linarith
    have hcp : ‖(y : ℂ) ^ s‖ = y ^ (-1 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, hsre]
    rw [norm_div, norm_mul, norm_neg, hcp, div_le_iff₀ hspos]
    have hp := hpt t htT
    have hyp : 0 ≤ y ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
    calc ‖deriv χ.LFunction s / χ.LFunction s‖ * y ^ (-1 / 2 : ℝ)
        ≤ K * y ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hp hyp
      _ = K * y ^ (-1 / 2 : ℝ) * 2 * (1 / 2) := by ring
      _ ≤ K * y ^ (-1 / 2 : ℝ) * 2 * ‖s‖ :=
          mul_le_mul_of_nonneg_left hsn (by positivity)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hint
  have hTT : |T - -T| = 2 * T := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
  rw [hTT] at hI
  have hyy : y ^ (-1 / 2 : ℝ) * y = y ^ (1 / 2 : ℝ) := by
    have := Real.rpow_add hy0 (-1 / 2 : ℝ) 1
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hpi : (1 / (2 * π) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hpi0 : (0 : ℝ) ≤ 1 / (2 * π) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpi0]
  have hsq : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
  have hyp : 0 ≤ y ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
  calc 1 / (2 * π) * ‖∫ t in (-T)..T, _‖
      ≤ 1 * (K * y ^ (-1 / 2 : ℝ) * 2 * (2 * T)) :=
        mul_le_mul hpi hI (norm_nonneg _) zero_le_one
    _ ≤ K * y ^ (-1 / 2 : ℝ) * 2 * (2 * y) := by
        rw [one_mul]
        have : 0 ≤ K * y ^ (-1 / 2 : ℝ) * 2 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ = 4 * K * (y ^ (-1 / 2 : ℝ) * y) := by ring
    _ = 4 * K * y ^ (1 / 2 : ℝ) := by rw [hyy]
    _ ≤ 4 * (B + 1 + C) * (y ^ (1 / 2 : ℝ) * Λy ^ 2) := by
        rw [hK]
        have h2 : Λy ≤ Λy ^ 2 := by nlinarith
        have : 0 ≤ (B + 1 + C) * y ^ (1 / 2 : ℝ) := by positivity
        nlinarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
