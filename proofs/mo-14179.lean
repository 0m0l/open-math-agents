import OMAStatements.S_mo_14179

/-!
Source: https://mathoverflow.net/questions/14179
Credit: @Kay0k1

Monodromy model for a connected locus with markings forming a group torsor. Components given by right multiplication by loop monodromies are left cosets; connectedness iff monodromy is onto. No trigonal monodromy computation.
-/

open OMA.S_mo_14179

theorem OMA.solution : type_of% @OMA.S_mo_14179.main := by
  intro G H _ _ ρ
  constructor
  · intro x y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, by simp⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [ha]; simp⟩
  · constructor
    · intro h y
      obtain ⟨a, ha⟩ := h 1 y
      exact ⟨a, by simpa using ha⟩
    · intro h x y
      obtain ⟨a, ha⟩ := h (x⁻¹ * y)
      exact ⟨a, by rw [ha]; simp⟩
