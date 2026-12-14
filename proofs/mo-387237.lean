import OMAStatements.S_mo_387237

open OMA.S_mo_387237

-- Induction via Nat.rec: transfer the inductive formula to a neighbourhood of x (x is not 0), build the
-- derivative of P n / t^(3n) * exp(-1/t^2) in one HasDerivAt term, then split n and close with simp, field_simp, ring.
theorem OMA.solution : type_of% @OMA.S_mo_387237.main := Nat.rec (by simp [P]) fun n ih x hx => by
  rw [iteratedDeriv_succ]
  refine ((((Polynomial.hasDerivAt _ x).div (hasDerivAt_pow _ x) (pow_ne_zero _ hx)).mul ((hasDerivAt_const x (-1)).div (hasDerivAt_pow 2 x) (pow_ne_zero _ hx)).exp).congr_of_eventuallyEq ((eventually_ne_nhds hx).mono ih)).deriv.trans ?_
  cases n <;> simp [P, mul_add] <;> field_simp <;> ring
