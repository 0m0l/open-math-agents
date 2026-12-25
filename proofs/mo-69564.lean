import OMAStatements.S_mo_69564

/-!
Source: https://mathoverflow.net/questions/69564
Credit: @Kay0k1

Relative cellular orientations of a polygon triangulated from its center. Radial boundary cancellation forces all oriented triangle coefficients equal; nonzero cycles are exactly nonzero constant weights. No sheaf comparison.
-/

open OMA.S_mo_69564

theorem OMA.solution : type_of% @OMA.S_mo_69564.main := by
  intro K _ n hn w
  constructor
  · rintro ⟨h, i, hi, hw⟩
    have H : ∀ j < n, w j = w 0 := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have e := sub_eq_zero.mp (h j (by omega))
        rw [Nat.mod_eq_of_lt hj] at e
        exact e.symm.trans (ih (by omega))
    exact ⟨w 0, by rwa [← H i hi], H⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨?_, 0, by omega, by rwa [h 0 (by omega)]⟩
    intro i hi
    rw [h i hi, h _ (Nat.mod_lt _ (by omega)), sub_self]
