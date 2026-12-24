import OMAStatements.S_mo_167807

/-!
Source: https://mathoverflow.net/questions/167807
Credit: @Kay0k1

Numerical multisection criterion: in a real cohomology model with fiber pairing detecting classes, positive degree gives generation; a nonzero invisible class obstructs it. No sheaf comparison.
-/

open OMA.S_mo_167807

theorem OMA.solution : type_of% @OMA.S_mo_167807.main := by
  intro V _ _ L s hs
  constructor
  · intro h x y e
    obtain ⟨a, rfl⟩ := h x
    obtain ⟨b, rfl⟩ := h y
    simp only [map_smul, smul_eq_mul] at e
    rw [mul_right_cancel₀ hs.ne' e]
  · intro h x
    refine ⟨L x / L s, h ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hs.ne']
