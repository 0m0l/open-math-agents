import OMAStatements.S_mo_234407
/-
Source: https://mathoverflow.net/questions/234407
Credit: @Kay0k1
Explicit cyclic covers of the punctured complex line for nZ: the graph x=y^n has unique base coordinate and nonzero vertical Jacobian everywhere. No fundamental group classification.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234407.main := by
  intro n hn y hy
  refine ⟨⟨y^n, ⟨pow_ne_zero _ hy, sub_self _⟩, fun x hx => (sub_eq_zero.mp hx.2).symm⟩, ?_⟩
  rw [(hasDerivAt_pow n y).deriv]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hy)
