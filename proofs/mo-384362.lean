import OMAStatements.S_mo_384362

theorem OMA.solution : type_of% @OMA.S_mo_384362.main := by
  intro k A _ _ _
  constructor
  · have hsurj : Function.Surjective (LinearMap.mul' k A) := by
      intro a
      exact ⟨TensorProduct.tmul k a 1, by simp⟩
    exact ⟨LinearMap.quotKerEquivOfSurjective (LinearMap.mul' k A) hsurj⟩
  · have hzero : OMA.S_mo_384362.hochschildB1 k A = 0 := by
      apply TensorProduct.ext'
      intro a b
      simp [OMA.S_mo_384362.hochschildB1, mul_comm]
    rw [hzero, LinearMap.range_zero]
    exact ⟨Submodule.quotEquivOfEqBot ⊥ rfl⟩
