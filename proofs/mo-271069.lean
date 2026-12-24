import OMAStatements.S_mo_271069

/-!
Source: https://mathoverflow.net/questions/271069
Credit: @Kay0k1

Numerical Wall data for the cubic core. Given the coefficients of (1+H)^5/(1+3H), degree three, Euler and connected sum identities and invariance of the Pontryagin pairing, compute the genus and pairing. No smooth realization theorem.
-/

open OMA.S_mo_271069

theorem OMA.solution : type_of% @OMA.S_mo_271069.main := by
  intro a b c d k p ha hb hc hd hk hp
  have h : a = 2 := by omega
  subst a
  norm_num at hp
  omega
