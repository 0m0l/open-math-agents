import OMAStatements.S_mo_230618
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_230618.main := by
  intro E _ _ e
  have hfun : OMA.S_mo_230618.extension e =
      fun x : E => ((1 / 2 : ℝ) * (1 + ⟪x, x⟫_ℝ)) • e - ⟪e, x⟫_ℝ • x := rfl
  -- explicit formula for the derivative
  have hD : ∀ x u : E, fderiv ℝ (OMA.S_mo_230618.extension e) x u =
      ⟪x, u⟫_ℝ • e - ⟪e, u⟫_ℝ • x - ⟪e, x⟫_ℝ • u := by
    intro x u
    have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have h2 := ((h1.const_add 1).const_mul (1 / 2 : ℝ)).smul_const e
    have h4 := (hasFDerivAt_const e x).inner ℝ (hasFDerivAt_id x)
    have h5 := h4.smul (hasFDerivAt_id x)
    have h6 : HasFDerivAt (fun y : E => ((1 / 2 : ℝ) * (1 + ⟪y, y⟫_ℝ)) • e - ⟪e, y⟫_ℝ • y) _ x :=
      h2.sub h5
    rw [hfun, h6.fderiv]
    simp [fderivInnerCLM_apply]
    rw [real_inner_comm x u, show (2⁻¹ : ℝ) * (⟪x, u⟫_ℝ + ⟪x, u⟫_ℝ) = ⟪x, u⟫_ℝ by ring]
    abel
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact ((contDiff_const.mul (contDiff_const.add (contDiff_id.inner ℝ contDiff_id))).smul
      contDiff_const).sub ((contDiff_const.inner ℝ contDiff_id).smul contDiff_id)
  · intro x hx
    rw [hfun]
    simp only
    rw [hx]
    norm_num
  · intro x u v
    rw [hD, hD]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm u e, real_inner_comm u x, real_inner_comm v x]
    ring
