import OMAStatements.S_mo_213098

-- T f = -(f composed with the coordinate swap); the derivative of a composition with a linear
-- equivalence needs no smoothness, so one norm_num call settles every equation.
open OMA.S_mo_213098 ContinuousLinearEquiv in
theorem OMA.solution : type_of% @OMA.S_mo_213098.main := by
  refine ⟨fun f => -(f ∘ prodComm ℝ ℝ ℝ), fun f hf => (hf.comp (prodComm ℝ ℝ ℝ).contDiff).neg, ?_, ?_, ?_, ?_, ?_, fun ⟨h, k⟩ => absurd (congrFun (k 1 contDiff_const) 0) (by norm_num)⟩ <;> norm_num [funext_iff, bracket, fderiv_neg, comp_right_fderiv, add_comm]
