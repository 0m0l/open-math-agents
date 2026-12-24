import OMAStatements.S_mo_83084

/-!
Write |x| <= 1 as x^2 <= 1 (sq_le_one_iff_abs_le_one); field_simp clears the denominator
sqrt a ^ 2 * sqrt c ^ 2 = a c, and both claims reduce to the hypothesis b^2 <= a c.
-/

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := fun a b c ha hc h => by
  rw [← sq_le_one_iff_abs_le_one]
  field_simp
  simp_all [le_of_lt]
