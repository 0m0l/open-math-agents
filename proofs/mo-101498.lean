import OMAStatements.S_mo_101498

/-!
Source: https://mathoverflow.net/questions/101498
Credit: @Kay0k1

One spatial dimension, quadratic profiles with arbitrary time offset and
arbitrary uniformly elliptic scalar F. The equation determines the offset
derivative and the spatial gradient is globally Lipschitz with exact modulus.
Classical structured solutions only, not general viscosity regularity.
-/

open OMA.S_mo_101498

theorem OMA.solution : type_of% @OMA.S_mo_101498.main := by
  intro F a b g hg u
  have dx (t : ℝ) : deriv (u t) = fun x => 2*a*x+b := by
    funext x
    apply HasDerivAt.deriv
    unfold u
    convert ((((hasDerivAt_id' x).pow 2).const_mul a).add
      ((hasDerivAt_id' x).const_mul b)).add_const (g t) using 1 <;> first | rfl | (push_cast; ring)
  constructor
  · intro t x
    rw [dx, (((hasDerivAt_id' x).const_mul (2*a)).add_const b).deriv]
    simpa [u] using ((hg t).const_add (a*x^2+b*x)).deriv
  · intro t s x y
    rw [dx, dx, ← abs_mul]
    congr 1
    ring
