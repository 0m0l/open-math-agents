import OMAStatements.S_mo_446400
open OMA.S_mo_446400

-- Unfold Q so Q (-x) and Q x coincide, rewrite a^2 = P^2 as a = P or a = -P, and let aesop
-- rule out a = -P via the constant coefficient (-1 = 1 is impossible in characteristic zero).
theorem OMA.solution : type_of% @OMA.S_mo_446400.main := by
  intro K _ _ r x a
  simp only [Q, neg_div, pow_mul, neg_sq, ← sq, Finset.prod_pow, sq_eq_sq_iff_eq_or_eq_neg]
  aesop (add simp neg_one_eq_one_iff)
