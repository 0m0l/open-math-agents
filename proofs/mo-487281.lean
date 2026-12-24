import OMAStatements.S_mo_487281

theorem OMA.solution : type_of% @OMA.S_mo_487281.main := by
  intro n α β hα hβ
  constructor
  · intro x
    have hcomp : (α * β).symm = β.symm ∘ α.symm := rfl
    rw [hcomp, fderiv_comp x (hβ (α.symm x)) (hα x)]
    change LinearMap.det ((fderiv ℝ β.symm (α.symm x)).toLinearMap.comp
      (fderiv ℝ α.symm x).toLinearMap) = _
    rw [LinearMap.det_comp, mul_comm]
  · intro x
    have hid : ((1 : Equiv.Perm (Fin n → ℝ)).symm : (Fin n → ℝ) → (Fin n → ℝ)) = id := rfl
    rw [hid, fderiv_id]
    exact LinearMap.det_id
