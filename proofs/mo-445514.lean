import OMAStatements.S_mo_445514
open OMA.S_mo_445514 MvPolynomial

-- Strip the constant factor, then one contextual simp handles both induction cases via bind₁_monomial.
theorem OMA.solution : type_of% @OMA.S_mo_445514.main := by
  refine ⟨fun n p m => ?_, fun _ => Nat.multinomial_spec _ _⟩
  rw [coeff_C_mul, mul_assoc]
  congr 1
  induction p using induction_on' <;> simp_all +contextual [scale, factor, add_mul, bind₁_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, prod_X_pow_eq_monomial, coeff_monomial, mul_comm]
