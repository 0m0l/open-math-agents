import OMAStatements.S_mo_343626

/-!
Source: https://mathoverflow.net/questions/343626
Credit: @Kay0k1

Split K-zero of a point presented by the trivial groupoid, in the dimension model for finite dimensional complex vector spaces. Formal differences modulo stabilization are classified bijectively by integers. No general stack descent.
-/

open OMA.S_mo_343626

theorem OMA.solution : type_of% @OMA.S_mo_343626.main := by
  constructor
  · intro a b c d
    constructor
    · intro h
      exact ⟨0, by omega⟩
    · rintro ⟨k,h⟩
      omega
  · intro z
    exact ⟨z.toNat, (-z).toNat, by omega⟩
