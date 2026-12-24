import OMAStatements.S_mo_238130

/-!
Source: https://mathoverflow.net/questions/238130
Credit: @Kay0k1

Real rank-one flag obstruction: the compact rotation group contains a quarter-turn stabilizing no real line, so its standard plane has no invariant complete real flag. This concerns triangularization over the base field, not nonexistence of all moduli constructions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238130.main := by
  rintro ⟨x,y,a,h,hx,hy⟩
  have e : x^2 + y^2 = 0 := by
    linear_combination x * hy - y * hx
  rcases h with h | h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg y]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg x]
