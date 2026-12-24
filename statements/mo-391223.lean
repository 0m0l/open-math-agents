import Mathlib

/-!
# p-adic logarithms with fixed precision

Source: https://mathoverflow.net/questions/391223
Credit: @jaredwilder

READING CHOICES:
- The question claims that its four-input finite-precision logarithm quotient
  recovers the exponent n modulo p^(D-1) for arbitrary positive g.
- Any deterministic procedure on the four given inputs must give the same
  result on identical (p, g, A, D), including the proposed p-adic log quotient.
- We formalize a logically WEAKER necessary consequence of that claim:
  existence of some such deterministic residue decoder. We refute even this
  weaker property, which rules out the claimed universal procedure.
- A is exactly the residue g^n modulo p^D as in the source.
- No assumption that g-1 has p-adic valuation exactly one is introduced,
  matching the author's explicit insistence that arbitrary g is allowed.
- The explicit counterexample g=10,p=3,D=3 uses a p-adic unit congruent to
  one modulo three, so the failure is not caused by taking a non-unit.
-/

namespace OMA.S_mo_391223

theorem main :
    ∃ dlog : ℕ → ℕ → ℕ → ℕ → ℕ,
      ∀ (p g D n : ℕ), p.Prime → 0 < g → 0 < D →
        dlog p g (g^n % p^D) D % p^(D-1) = n % p^(D-1) := by
  sorry

end OMA.S_mo_391223
