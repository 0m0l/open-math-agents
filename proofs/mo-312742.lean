import OMAStatements.S_mo_312742

/-!
Source: https://mathoverflow.net/questions/312742
Credit: @Kay0k1

Conditional character degrees for the rank-three action on singular points of minus type in dimension 16 over F2. Given the two nonconstant irreducible constituents, polar graph quadratic relation on them and trace zero, their degrees are forced. Does not construct the action or full table.
-/

open OMA.S_mo_312742

theorem OMA.solution : type_of% @OMA.S_mo_312742.main := by
  intro r s f g h hr hs hd ht
  have a : (r-63)*(r+129) = 0 := by linarith
  have b : (s-63)*(s+129) = 0 := by linarith
  have R : r = 63 := by rcases mul_eq_zero.mp a with ha|ha <;> rcases mul_eq_zero.mp b with hb|hb <;> omega
  have S : s = -129 := by rcases mul_eq_zero.mp b with hb|hb <;> omega
  subst r; subst s
  exact ⟨rfl,rfl,by linarith,by linarith⟩
