import OMAStatements.S_mo_123363
/-!
Source: https://mathoverflow.net/questions/123363
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Affine line Rees action on polynomials over an arbitrary commutative ring. Iterated scaled differentiation commuted past the coordinate yields the exact order-lowering correction for every positive order. At parameter zero the correction vanishes and at one this gives the Weyl rule. No derived equivalence is asserted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_123363.main := by
  intro R _ h p n D
  induction n with
  | zero =>
    simp [D, Polynomial.derivative_mul]
    <;> ring
  | succ n ih =>
    rw [Function.iterate_succ_apply' D (n+1), ih]
    rw [Function.iterate_succ_apply' D (n+1), Function.iterate_succ_apply' D n]
    dsimp [D]
    simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_C, Polynomial.derivative_one, Polynomial.derivative_natCast,
      Nat.cast_succ]
    ring
