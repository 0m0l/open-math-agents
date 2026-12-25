import OMAStatements.S_mo_312742

theorem OMA.solution : type_of% @OMA.S_mo_312742.main := by
  intro r s f g h hr hs hsum ht
  have roots (x : ℤ) (he : x^2 + 66*x = 8127) : x = 63 ∨ x = -129 := by
    have hx : (x-63)*(x+129) = 0 := by linarith
    rcases mul_eq_zero.mp hx with h|h <;> omega
  have er : r = 63 := by have := roots r hr; have := roots s hs; omega
  have es : s = -129 := by have := roots s hs; omega
  subst r
  subst s
  norm_num at hsum ht
  omega
