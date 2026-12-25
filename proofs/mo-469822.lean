import OMAStatements.S_mo_469822

/-!
Source: https://mathoverflow.net/questions/469822
Credit: @Kay0k1

Away from p, assuming the Tate shear model with surjective tame parameter, inertia acts trivially exactly when p divides the discriminant valuation. No derivation of the model or flatness claim.
-/

open OMA.S_mo_469822

theorem OMA.solution : type_of% @OMA.S_mo_469822.main := by
  intro p m hp I t ht
  obtain ⟨i, hi⟩ := ht 1
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    simpa [hi] using h i 0 1
  · intro h i x y
    simp [h]
