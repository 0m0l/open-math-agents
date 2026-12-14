import OMAStatements.S_mo_344831

/-! Sharp trace inequality on an interval by completing the square. -/

namespace TraceBound
open MeasureTheory OMA.S_mo_344831 intervalIntegral

private theorem tanhDer (z : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z := by
  rw [show Real.tanh = (fun v : ℝ => Real.sinh v / Real.cosh v) from funext Real.tanh_eq_sinh_div_cosh]
  apply ((Real.hasDerivAt_sinh z).fun_div (Real.hasDerivAt_cosh z) (Real.cosh_pos z).ne').congr_deriv
  field_simp [ne_of_gt (Real.cosh_pos z)]

private theorem traceIdentity (L : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) :
    bulk L u = alpha L * ends L u + defect L u := by
  let t := fun x : ℝ => Real.tanh (x-L/2)
  let B := fun x : ℝ => (deriv u x)^2 + (u x)^2
  let D := fun x : ℝ => (deriv u x - t x * u x)^2
  have ut := hu.differentiable (by decide)
  have tc : Continuous t := by
    apply continuous_iff_continuousAt.2
    intro x
    exact ((tanhDer (x-L/2)).comp x ((hasDerivAt_id x).sub_const (L/2))).continuousAt
  have ud : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have cb : Continuous B := (ud.pow 2).add (hu.continuous.pow 2)
  have cd : Continuous D := (ud.sub (tc.mul hu.continuous)).pow 2
  have hder (x : ℝ) : HasDerivAt (fun y => t y * u y ^ 2) (B x - D x) x := by
    have a : HasDerivAt t (1 - t x ^ 2) x := by
      apply ((tanhDer (x-L/2)).comp x ((hasDerivAt_id x).sub_const (L/2))).congr_deriv
      simp [t]
    apply (a.fun_mul ((ut x).hasDerivAt.pow 2)).congr_deriv
    dsimp [B,D]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (fun x _ => hder x) ((cb.sub cd).intervalIntegrable 0 L)
  rw [intervalIntegral.integral_sub (cb.intervalIntegrable 0 L) (cd.intervalIntegrable 0 L)] at hi
  have hT : L - L/2 = L/2 := by ring
  simp [t, hT, Real.tanh_neg] at hi
  change (∫ x in (0:ℝ)..L, B x) = Real.tanh (L/2) * ((u 0)^2+(u L)^2) + ∫ x in (0:ℝ)..L, D x
  linarith

private theorem mode (L : ℝ) : ContDiff ℝ 1 (extremal L) ∧
    defect L (extremal L) = 0 ∧ 0 < ends L (extremal L) := by
  refine ⟨Real.contDiff_cosh.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
  · have hz (x : ℝ) : deriv (extremal L) x - Real.tanh (x-L/2) * extremal L x = 0 := by
      have h : HasDerivAt (extremal L) (Real.sinh (x-L/2)) x := by
        apply ((Real.hasDerivAt_cosh (x-L/2)).comp x ((hasDerivAt_id x).sub_const (L/2))).congr_deriv
        simp
      rw [h.deriv, Real.tanh_eq_sinh_div_cosh]
      dsimp [extremal]
      field_simp [(Real.cosh_pos (x-L/2)).ne'] <;> ring
    simp [defect, hz]
  · dsimp [ends, extremal]
    positivity

theorem complete : ∀ L : ℝ, 0 < L → IsLeast (normSq L) (1 + (alpha L)⁻¹) := by
  intro L hL
  have ha : 0 < alpha L := by
    rw [alpha, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  have hd (u : ℝ → ℝ) : 0 ≤ defect L u := by
    exact intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
  constructor
  · intro u hu
    have e := traceIdentity L u hu
    have he : ends L u ≤ (alpha L)⁻¹ * bulk L u := by
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ ha).mpr
      nlinarith [hd u]
    linarith
  · intro K hK
    obtain ⟨hs,hzero,hpos⟩ := mode L
    have e := traceIdentity L (extremal L) hs
    rw [hzero, add_zero] at e
    have b : 0 < bulk L (extremal L) := e.symm ▸ mul_pos ha hpos
    have he : ends L (extremal L) = (alpha L)⁻¹ * bulk L (extremal L) := by
      rw [e, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    have h := hK (extremal L) hs
    rw [he] at h
    apply le_of_mul_le_mul_right _ b
    linarith

end TraceBound

theorem OMA.solution : type_of% @OMA.S_mo_344831.main := TraceBound.complete
