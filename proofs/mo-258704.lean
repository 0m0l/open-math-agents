import OMAStatements.S_mo_258704

open OMA.S_mo_258704

namespace OMA.P_mo_258704
open MeasureTheory
open scoped FourierTransform SchwartzMap RealInnerProductSpace

lemma char_bound (a b : ℝ) :
    ‖((Real.fourierChar a : Circle) : ℂ) - (Real.fourierChar b : Circle)‖ ≤ 2 * Real.pi * |a - b| := by
  have h : ((Real.fourierChar a : Circle) : ℂ) - (Real.fourierChar b : Circle) =
      (Real.fourierChar b : Circle) *
        (Complex.exp (Complex.I * ((2 * Real.pi * (a - b) : ℝ) : ℂ)) - 1) := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply, mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Circle.norm_coe, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

lemma key {n : ℕ} (g : 𝓢(E n, ℂ)) (x y : E n) :
    ‖g x - g y‖ ≤ 2 * Real.pi * ‖x - y‖ * moment g := by
  set F : 𝓢(E n, ℂ) := 𝓕 g with hF
  have hinv : ∀ z, g z = ∫ v, Real.fourierChar ⟪v, z⟫ • F v := by
    intro z
    have h1 : (𝓕⁻ (𝓕 g) : 𝓢(E n, ℂ)) z = g z := by
      rw [FourierTransform.fourierInv_fourier_eq (F := 𝓢(E n, ℂ)) g]
    rw [← h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hint : ∀ z, Integrable (fun v => Real.fourierChar ⟪v, z⟫ • F v) := by
    intro z
    refine F.integrable.mono ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact ((Real.continuous_fourierChar.comp (by fun_prop)).smul F.continuous).aestronglyMeasurable
    · rw [Circle.norm_smul]
  have hmom : Integrable (fun v : E n => ‖v‖ * ‖F v‖) := by
    simpa using F.integrable_pow_mul volume 1
  rw [hinv x, hinv y, ← integral_sub (hint x) (hint y)]
  have hm : moment g = ∫ v, ‖v‖ * ‖F v‖ := rfl
  rw [hm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hmom.const_mul _) (Filter.Eventually.of_forall fun v => ?_)
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, ← sub_mul, norm_mul]
  have h2 := char_bound ⟪v, x⟫ ⟪v, y⟫
  rw [← inner_sub_right] at h2
  have h3 : |⟪v, x - y⟫| ≤ ‖v‖ * ‖x - y‖ := abs_real_inner_le_norm v (x - y)
  have h4 : 0 ≤ ‖F v‖ := norm_nonneg _
  calc ‖((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ) - (Real.fourierChar ⟪v, y⟫ : Circle)‖ * ‖F v‖
      ≤ (2 * Real.pi * |⟪v, x - y⟫|) * ‖F v‖ := mul_le_mul_of_nonneg_right h2 h4
    _ ≤ (2 * Real.pi * (‖v‖ * ‖x - y‖)) * ‖F v‖ := by gcongr
    _ = 2 * Real.pi * ‖x - y‖ * (‖v‖ * ‖F v‖) := by ring

end OMA.P_mo_258704

theorem OMA.solution : type_of% @OMA.S_mo_258704.main := by
  intro n B f hex x hx y hy hxy
  obtain ⟨g0, hg0⟩ := hex
  have hpos : 0 < 2 * Real.pi * ‖x - y‖ := by
    have : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    positivity
  refine le_csInf ⟨moment g0, g0, hg0, rfl⟩ ?_
  rintro r ⟨g, hg, rfl⟩
  rw [div_le_iff₀ hpos]
  have hk := OMA.P_mo_258704.key g x y
  rw [hg.2 x hx, hg.2 y hy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hk
  linarith
