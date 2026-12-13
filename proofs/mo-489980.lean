import OMAStatements.S_mo_489980

-- Substitute r, let field_simp cancel alpha in the radius, then both bounds follow by linarith
-- from |Re (s' - s0)| <= norm (s' - s0) and Re s0 = 1 + d L.
theorem OMA.solution : type_of% @OMA.S_mo_489980.main := by
  intro t c d a b r s z _ _ _ _ _ _ _ _ e _ _ n
  subst e
  field_simp at n
  rw [mul_div_assoc] at n
  constructor <;> linarith [abs_le.mp ((Complex.abs_re_le_norm _).trans n), Complex.sub_re z s]
