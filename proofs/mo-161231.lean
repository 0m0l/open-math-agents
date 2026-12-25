import OMAStatements.S_mo_161231

open Complex OMA.S_mo_161231

theorem OMA.solution : type_of% @OMA.S_mo_161231.main := by
  have h1 : Gammaℝ 1 = 1 := Gammaℝ_one
  have h2 : Gammaℂ 1 = 1 / (Real.pi : ℂ) := by
    rw [Gammaℂ_one]
  refine ⟨fun s => Gammaℝ_mul_Gammaℝ_add_one s, by rw [h1]; simp, h2, ?_⟩
  rw [h1, h2]
  intro h
  have h3 : (Real.pi : ℂ) = 1 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp at h
    exact_mod_cast h
  have h4 : Real.pi = 1 := by exact_mod_cast h3
  linarith [Real.pi_gt_three]
