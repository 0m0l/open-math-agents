import Mathlib
/-!
Source: https://mathoverflow.net/questions/123363
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Affine line Rees action on polynomials over an arbitrary commutative ring. Iterated scaled differentiation commuted past the coordinate yields the exact order-lowering correction for every positive order. At parameter zero the correction vanishes and at one this gives the Weyl rule. No derived equivalence is asserted.
-/

namespace OMA.S_mo_123363
theorem main :
    ∀ (R : Type) [CommRing R] (h : R) (p : Polynomial R) (n : ℕ),
    let D := fun q : Polynomial R => Polynomial.C h * Polynomial.derivative q
    D^[n+1] (Polynomial.X * p) =
      Polynomial.X * D^[n+1] p + ((n : Polynomial R) + 1) * Polynomial.C h * D^[n] p := by
  sorry
end OMA.S_mo_123363
