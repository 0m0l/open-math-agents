import OMAStatements.S_mo_453792
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set

theorem x212g_phi_surj : (fun y : ℝ => √y - (√y)⁻¹) '' Ioi 0 = univ := by
  ext u
  simp only [mem_image, mem_Ioi, mem_univ, iff_true]
  set r := √(u ^ 2 + 4) with hr
  have hr2 : r ^ 2 = u ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hru : u < r := by nlinarith
  set w := (u + r) / 2 with hw
  have hw0 : 0 < w := by rw [hw]; nlinarith
  refine ⟨w ^ 2, by positivity, ?_⟩
  rw [Real.sqrt_sq hw0.le]
  have hw2 : w * (w - u) = 1 := by rw [hw]; nlinarith
  have := eq_inv_of_mul_eq_one_right hw2
  linarith

theorem x212g_phi_inj : InjOn (fun y : ℝ => √y - (√y)⁻¹) (Ioi 0) := by
  refine StrictMonoOn.injOn fun a ha b hb hab => ?_
  have ha' : 0 < √a := Real.sqrt_pos.mpr ha
  have hab' : √a < √b := Real.sqrt_lt_sqrt (le_of_lt ha) hab
  have : (√b)⁻¹ < (√a)⁻¹ := inv_strictAnti₀ ha' hab'
  linarith

theorem x212g_inv_img : (fun y : ℝ => y⁻¹) '' Ioi 0 = Ioi 0 := by
  ext x
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact inv_pos.mpr hy
  · intro hx; exact ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩

theorem OMA.solution : type_of% @OMA.S_mo_453792.main := by
  intro z hz
  set F : ℝ → ℝ := fun y => Real.exp (-(y + y⁻¹) * z / 2) with hF
  set P : ℝ → ℝ := fun y => F y * (√y)⁻¹ with hP
  set Q : ℝ → ℝ := fun y => F y * (y * √y)⁻¹ with hQ
  have S1 : ∫ y in Ioi (0 : ℝ), Real.exp (-(y + y⁻¹) * z / 2) * y ^ (-(1 / 2 : ℝ)) =
      ∫ y in Ioi (0 : ℝ), P y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    simp only [hP, hF]
    rw [Real.rpow_neg (le_of_lt hy), ← Real.sqrt_eq_rpow]
  have S2 : ∫ y in Ioi (0 : ℝ), P y = ∫ y in Ioi (0 : ℝ), Q y := by
    have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
      (f := fun y : ℝ => y⁻¹) (f' := fun y => -(y ^ 2)⁻¹) measurableSet_Ioi
      (fun y hy => (hasDerivAt_inv (ne_of_gt hy)).hasDerivWithinAt) inv_injective.injOn P
    rw [x212g_inv_img] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    obtain ⟨w, hw0, rfl⟩ : ∃ w : ℝ, 0 < w ∧ y = w ^ 2 :=
      ⟨√y, Real.sqrt_pos.mpr hy0, (Real.sq_sqrt hy0.le).symm⟩
    simp only [hP, hQ, hF, smul_eq_mul, inv_inv, Real.sqrt_inv, Real.sqrt_sq hw0.le]
    rw [abs_neg, abs_of_pos (by positivity)]
    have : (w ^ 2)⁻¹ + w ^ 2 = w ^ 2 + (w ^ 2)⁻¹ := add_comm _ _
    rw [this]
    field_simp
  set φ : ℝ → ℝ := fun y => √y - (√y)⁻¹ with hφ
  set φ' : ℝ → ℝ := fun y => 1 / (2 * √y) + 1 / (2 * √y) / (√y) ^ 2 with hφ'
  have hderφ : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' y) (Ioi 0) y := by
    intro y hy
    have h1 := Real.hasDerivAt_sqrt (ne_of_gt hy)
    have h2 := h1.inv (ne_of_gt (Real.sqrt_pos.mpr hy))
    have h3 := h1.sub h2
    refine (h3.congr_deriv ?_).hasDerivWithinAt
    simp only [hφ']; ring
  set G : ℝ → ℝ := fun u => Real.exp (-(z / 2) * u ^ 2) * Real.exp (-z) with hG
  have hGint : Integrable G := (integrable_exp_neg_mul_sq (by linarith)).mul_const _
  have hGval : ∫ u, G u = Real.sqrt (Real.pi / (z / 2)) * Real.exp (-z) := by
    rw [hG, integral_mul_const, integral_gaussian]
  have hpt : EqOn (fun y => |φ' y| • G (φ y)) (fun y => (1 / 2) * (P y + Q y)) (Ioi 0) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    obtain ⟨w, hw0, rfl⟩ : ∃ w : ℝ, 0 < w ∧ y = w ^ 2 :=
      ⟨√y, Real.sqrt_pos.mpr hy0, (Real.sq_sqrt hy0.le).symm⟩
    simp only [hφ', hφ, hG, hP, hQ, hF, smul_eq_mul, Real.sqrt_sq hw0.le]
    rw [abs_of_pos (by positivity), ← Real.exp_add]
    have e : -(z / 2) * (w - w⁻¹) ^ 2 + -z = -(w ^ 2 + (w ^ 2)⁻¹) * z / 2 := by
      field_simp
      ring
    rw [e]
    field_simp
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderφ
    x212g_phi_inj G).mp (by rw [x212g_phi_surj]; exact hGint.integrableOn)
  have hval := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderφ
    x212g_phi_inj G
  rw [x212g_phi_surj, setIntegral_univ, setIntegral_congr_fun measurableSet_Ioi hpt] at hval
  rw [integrableOn_congr_fun hpt measurableSet_Ioi] at hint
  have hPnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ P y := fun y hy => by
    have : (0 : ℝ) < y := hy
    simp only [hP, hF]; positivity
  have hQnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ Q y := fun y hy => by
    have : (0 : ℝ) < y := hy
    simp only [hQ, hF]; positivity
  have hPm : Measurable P := by simp only [hP, hF]; fun_prop
  have hQm : Measurable Q := by simp only [hQ, hF]; fun_prop
  have hPi : IntegrableOn P (Ioi 0) := by
    refine Integrable.mono' (hint.const_mul 2) hPm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hPnn y hy)]
    have := hQnn y hy
    linarith
  have hQi : IntegrableOn Q (Ioi 0) := by
    refine Integrable.mono' (hint.const_mul 2) hQm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hQnn y hy)]
    have := hPnn y hy
    linarith
  rw [integral_const_mul, integral_add hPi hQi, ← S2, hGval] at hval
  rw [S1]
  have hsq : Real.sqrt (Real.pi / (z / 2)) = 2 * Real.sqrt (Real.pi / (2 * z)) := by
    have : Real.pi / (z / 2) = 2 ^ 2 * (Real.pi / (2 * z)) := by field_simp
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hsq] at hval
  linarith
