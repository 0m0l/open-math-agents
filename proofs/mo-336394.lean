import OMAStatements.S_mo_336394

/-!
Source: https://mathoverflow.net/questions/336394
Credit: @Kay0k1

Split K0 obstruction for product coefficients: in the two rank coordinates of a product of fields, diagonal Tate generators cannot generate the first idempotent summand, even by fractions with nonzero denominator. This tests additivity, not a computation of DM.
-/

open OMA.S_mo_336394

theorem OMA.solution : type_of% @OMA.S_mo_336394.main := by
  intro L p q h
  constructor
  · simp
  · intro e
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    simp at a b
    exact h (a.trans b.symm)
