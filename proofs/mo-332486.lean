import OMAStatements.S_mo_332486

/-!
Source: https://mathoverflow.net/questions/332486
Credit: @Kay0k1

Exact obstruction criterion in an additive long exact Ext segment: the quotient map is nonzero iff the connecting map is not injective. Gives the vanishing-of-next-Ext case, not general category O.
-/

open OMA.S_mo_332486

theorem OMA.solution : type_of% @OMA.S_mo_332486.main := by
  intro A B C _ _ _ q δ h
  constructor
  · intro hn hi
    apply hn
    ext a
    exact hi ((h _).mpr ⟨a, rfl⟩ |>.trans (map_zero δ).symm)
  · intro hn hz
    apply hn
    intro x y e
    obtain ⟨a, ha⟩ := (h (x-y)).mp (by rw [map_sub, e, sub_self])
    exact sub_eq_zero.mp (by simpa [hz] using ha.symm)
