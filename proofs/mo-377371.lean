import OMAStatements.S_mo_377371
open OMA.S_mo_377371 Complex

-- Term-mode skeleton; uniqueness from t = 0, 1, -1 by linear_combination on the unfolded hypothesis.
theorem OMA.solution : type_of% @OMA.S_mo_377371.main := ⟨fun a b c => ⟨(-b/2, -I*(a+c)/2, (a-c)/2), fun t => by simp [vel]; ring_nf; simp; ring, fun ⟨x, y, z⟩ h => by
    simp [vel, Prod.ext_iff] at *
    exact ⟨by linear_combination (h (-1) - h 1)/4, by linear_combination -I/4*(h 1 + h (-1)) + y*I_sq, by linear_combination (h 1 + h (-1))/4 - h 0⟩⟩,
  fun _ _ _ _ _ _ _ _ => by simp [vel, act]; field_simp; ring_nf; simp; ring⟩
