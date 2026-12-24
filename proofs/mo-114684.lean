import OMAStatements.S_mo_114684
/- Source: https://mathoverflow.net/questions/114684
Credit: @Kay0k1
Abstract joint image criterion with arbitrary character twists. Given the determinant law and surjectivity on parameters, maximality is equivalent to containing the full joint kernel. No modular independence theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_114684.main := by
  intro G H T D _ _ _ _ r d χ w sur law
  constructor
  · intro full h hh
    exact (full h).mpr ⟨1, (map_one w).trans hh.symm⟩
  intro ker h
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨χ g, (law g).symm⟩
  rintro ⟨t, ht⟩
  obtain ⟨g, rfl⟩ := sur t
  obtain ⟨k, hk⟩ := ker (h * (r g)⁻¹) (by rw [map_mul, map_inv, law, ht, mul_inv_cancel])
  exact ⟨k * g, by rw [map_mul, hk, inv_mul_cancel_right]⟩
