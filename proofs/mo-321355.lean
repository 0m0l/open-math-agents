import OMAStatements.S_mo_321355
open OMA.S_mo_321355 Polynomial

-- Iterated transfer at s is the sum of X ^ visits over all words (induction, splitting words with Fin.consEquiv).
theorem OMA.solution : type_of% @OMA.S_mo_321355.main := by
  intro n _ m k
  suffices ∀ s, (transfer^[m] fun t : State n => X ^ dark t) s = ∑ w, X ^ visits m s w by
    simp [series, this, coeff_X_pow, eq_comm]
  induction m <;> intro s
  · simp [visits]
  rw [← (Fin.consEquiv _).sum_comp]
  simp [Fintype.sum_prod_type, Function.iterate_succ_apply', transfer, visits, pow_add, Finset.mul_sum, *]
  rfl
