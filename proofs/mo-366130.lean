import OMAStatements.S_mo_366130
import Mathlib

namespace OMA.W3003

open MeasureTheory Set

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨100, 150, by norm_num, by norm_num⟩

noncomputable def KK : SchwartzMap ℝ ℂ :=
  HasCompactSupport.toSchwartzMap (f := fun x : ℝ => Complex.ofRealCLM (bump x))
    (bump.hasCompactSupport.comp_left (g := ⇑Complex.ofRealCLM) (map_zero _))
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

theorem KK_apply (x : ℝ) : KK x = ((bump x : ℝ) : ℂ) := by
  change Complex.ofRealCLM (bump x) = _
  simp

theorem KK_even (r : ℝ) : KK (-r) = KK r := by
  rw [KK_apply, KK_apply, bump.neg]

theorem KK_one (r : ℝ) (hr : |r| ≤ 100) : KK r = 1 := by
  rw [KK_apply, bump.one_of_mem_closedBall]
  · simp
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hr

theorem KK_zero (r : ℝ) (hr : 150 ≤ |r|) : KK r = 0 := by
  rw [KK_apply, bump.zero_of_le_dist]
  · simp
  · rw [Real.dist_eq, sub_zero]
    exact hr

theorem sphere3 (r : ℝ) (hr : r ≠ 0) :
    OMA.S_mo_366130.sphereTransform 3 r = Real.sin r / r := by
  have h0 : ∀ t : ℝ, OMA.S_mo_366130.latitudeWeight 3 t = 1 := by
    intro t
    unfold OMA.S_mo_366130.latitudeWeight
    norm_num
  unfold OMA.S_mo_366130.sphereTransform
  rw [if_neg (by norm_num)]
  simp only [h0, mul_one]
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hr, integral_cos]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, mul_neg, Real.sin_neg]
  field_simp

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_366130.main) := by
  intro h
  obtain ⟨C, hC0, hC⟩ := h 3 (by norm_num) KK KK_even (fun r hr => KK_one r hr.le)
  set m := Nat.ceil C with hm
  have hk := hC (m + 1) (by omega)
  set A : ℝ := 2 ^ m with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hCA : C < A := by
    have h1 : C ≤ (m : ℝ) := Nat.le_ceil C
    have h2 : (m : ℝ) < 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self : m < 2 ^ m)
    linarith
  have hpt : ∀ r ∈ Icc (150 * A) (200 * A), 150 * A * Real.sin r ^ 2 ≤
      r ^ (3 - 1) * ‖OMA.S_mo_366130.dyadicKernel 3 KK (m + 1) r‖ := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := hr
    have hrpos : 0 < r := by linarith
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * A := by rw [pow_succ, hA]; ring
    have hk1 : KK (r / 2 ^ (m + 1)) = 1 := by
      apply KK_one
      rw [hpow, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      linarith
    have hk2 : KK (r / 2 ^ (m + 1 - 1)) = 0 := by
      apply KK_zero
      rw [Nat.add_sub_cancel, ← hA, abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
      linarith
    unfold OMA.S_mo_366130.dyadicKernel
    rw [hk1, hk2, sphere3 r hrpos.ne', sub_zero, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos hrpos]
    have hs1 : |Real.sin r| ≤ 1 := Real.abs_sin_le_one r
    have hs2 : Real.sin r ^ 2 ≤ |Real.sin r| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin r)]
    have e : r ^ (3 - 1) * (|Real.sin r| / r) = r * |Real.sin r| := by
      norm_num
      field_simp
    rw [e]
    have : 150 * A * Real.sin r ^ 2 ≤ 150 * A * |Real.sin r| :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    nlinarith [abs_nonneg (Real.sin r)]
  have hint : ∫ r in Icc (150 * A) (200 * A), 150 * A * Real.sin r ^ 2 =
      150 * A * ((Real.sin (150 * A) * Real.cos (150 * A) -
        Real.sin (200 * A) * Real.cos (200 * A) + 200 * A - 150 * A) / 2) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul, integral_sin_sq]
  have hlow : ENNReal.ofReal (150 * A * ((50 * A - 1) / 2)) ≤
      OMA.S_mo_366130.kernelL1 3 KK (m + 1) := by
    unfold OMA.S_mo_366130.kernelL1
    calc ENNReal.ofReal (150 * A * ((50 * A - 1) / 2))
        ≤ ENNReal.ofReal (∫ r in Icc (150 * A) (200 * A), 150 * A * Real.sin r ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hint]
          have a1 := Real.sin_sq_add_cos_sq (150 * A)
          have a2 := Real.sin_sq_add_cos_sq (200 * A)
          have b1 := sq_nonneg (Real.sin (150 * A) + Real.cos (150 * A))
          have b2 := sq_nonneg (Real.sin (200 * A) - Real.cos (200 * A))
          have hA0 : 0 < 150 * A := by positivity
          apply mul_le_mul_of_nonneg_left _ hA0.le
          nlinarith
      _ = ∫⁻ r in Icc (150 * A) (200 * A), ENNReal.ofReal (150 * A * Real.sin r ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (by fun_prop : Continuous fun r : ℝ => 150 * A * Real.sin r ^ 2).integrableOn_Icc
          · exact Filter.Eventually.of_forall fun r => by positivity
      _ ≤ ∫⁻ r in Icc (150 * A) (200 * A), ENNReal.ofReal
            (r ^ (3 - 1) * ‖OMA.S_mo_366130.dyadicKernel 3 KK (m + 1) r‖) :=
          setLIntegral_mono' measurableSet_Icc fun r hr => ENNReal.ofReal_le_ofReal (hpt r hr)
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal
            (r ^ (3 - 1) * ‖OMA.S_mo_366130.dyadicKernel 3 KK (m + 1) r‖) := by
          apply lintegral_mono_set
          intro r hr
          exact lt_of_lt_of_le (by positivity) hr.1
  have hfin := hlow.trans hk
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  have hpow : (2 : ℝ) ^ (m + 1) = 2 * A := by rw [pow_succ, hA]; ring
  rw [hpow] at hfin
  nlinarith

end OMA.W3003

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366130.main) := OMA.W3003.disproof_aux
