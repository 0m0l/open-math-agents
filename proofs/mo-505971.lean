import OMAStatements.S_mo_505971

open OMA.S_mo_505971

theorem OMA.solution : type_of% @OMA.S_mo_505971.main := by
  intro S
  constructor
  · rintro ⟨hi, _, hc⟩
    exact ⟨hi, hc⟩
  · rintro ⟨hi, hc⟩
    refine ⟨hi, ?_, hc⟩
    intro A hA
    refine ⟨ModularGroup.S * A⁻¹ * ModularGroup.S⁻¹,
      hc A⁻¹ (hi A hA) ModularGroup.S, ?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply]
