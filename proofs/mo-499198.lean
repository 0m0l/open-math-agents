import OMAStatements.S_mo_499198

/-!
Source: https://mathoverflow.net/questions/499198
Credit: @Kay0k1

Numerical exclusion for split cotangent bundles with square-zero Chern roots, as on products of curves. With c1 squared equal to twice c2 and a positive top intersection, the proposed equality is impossible. No general ampleness claim.
-/

open OMA.S_mo_499198

theorem OMA.solution : type_of% @OMA.S_mo_499198.main := by
  intro n x y h k
  rw [h] at k ⊢
  linarith
