import OMAStatements.S_mo_336974

/-!
Source: https://mathoverflow.net/questions/336974
Credit: @Kay0k1

First Eisenstein jet mechanism: differentiating a holomorphic scalar eigenfamily pointwise yields a generalized eigenvector relation, nontrivial when the eigenvalue varies and the value is nonzero. No automorphic spanning theorem.
-/

open OMA.S_mo_336974

theorem OMA.solution : type_of% @OMA.S_mo_336974.main := by
  intro E TE l z v w u hE hT hl h hu hz
  have he : TE = fun s => l s * E s := funext h
  rw [he] at hT
  have hw := hT.unique (hl.mul hE)
  constructor
  · linear_combination hw
  · intro eq
    exact mul_ne_zero hu hz (by linear_combination eq - hw)
