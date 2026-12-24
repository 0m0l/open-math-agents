import OMAStatements.S_mo_311890
import Mathlib
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  unfold OMA.S_mo_311890.Q
  have hc : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => ne_of_gt (Real.cosh_pos x)
  have h1 : ∀ x : ℝ, deriv (fun y : ℝ => (Real.cosh y)⁻¹) x = -Real.sinh x / (Real.cosh x)^2 := by
    intro x
    convert ((Real.hasDerivAt_cosh x).inv (hc x)).deriv using 1
    rfl
  have h2 : ∀ x : ℝ, deriv (deriv (fun y : ℝ => (Real.cosh y)⁻¹)) x = 2 * (Real.sinh x)^2 / (Real.cosh x)^3 - 1 / Real.cosh x := by
    intro x
    rw [show deriv (fun y : ℝ => (Real.cosh y)⁻¹) = (fun y => -Real.sinh y / (Real.cosh y)^2) by funext y; exact h1 y]
    have h := ((Real.hasDerivAt_sinh x).neg.div ((Real.hasDerivAt_cosh x).pow 2) (pow_ne_zero 2 (hc x))).deriv
    convert h using 1
    · rfl
    · simp only [Pi.pow_apply, Pi.neg_apply] 
      field_simp [hc x]
      ring
  refine ⟨by fun_prop, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [h2]
    field_simp [hc x]
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  · rw [h1]
    simp
  · intro x
    positivity
  · have he : Tendsto (fun x : ℝ => Real.exp x) atTop atTop := Real.tendsto_exp_atTop
    have hc' : Tendsto (fun x : ℝ => Real.cosh x) atTop atTop := by
      rw [show Real.cosh = fun x => (Real.exp x + Real.exp (-x)) / 2 by funext x; rw [Real.cosh_eq]]
      apply Tendsto.atTop_div_const (by norm_num)
      apply Tendsto.atTop_add
      · exact he
      · exact Real.tendsto_exp_neg_atTop_nhds_zero
    exact tendsto_inv_atTop_zero.comp hc'
