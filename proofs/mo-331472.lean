import OMAStatements.S_mo_331472
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_331472.main := by
  intro n z
  constructor
  · exact monic_prod_X_sub_C z Finset.univ
  constructor
  · intro σ
    exact Equiv.prod_comp σ (fun i => X - C (z i))
  · intro t
    simp [OMA.S_mo_331472.divisorPolynomial, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
