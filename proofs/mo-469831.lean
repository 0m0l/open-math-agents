import OMAStatements.S_mo_469831

-- Idea: take the shear (x, y) -> (x, y + x) as a ContinuousLinearEquiv (skewProd), so smoothness, linearity
-- and the derivative of the inverse come from the library; contextual simp handles slices and actions.
theorem OMA.solution : type_of% @OMA.S_mo_469831.main := by
  let c : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := .skewProd (.refl _ _) (.refl _ _) 1
  refine ⟨c.toEquiv, ?_, fun n => ⟨c.contDiff, c.symm.contDiff⟩, fun p q => ?_, fun p q => ?_, ⟨?_, fun x y => ⟨(y-x) • c.symm 1, ?_⟩⟩, ⟨?_, fun x y => ⟨(y-x) • c.symm 1, ?_⟩⟩, 1, ?_⟩ <;> simp +contextual
  norm_num [c, OMA.S_mo_469831.sq, c.symm.fderiv]
