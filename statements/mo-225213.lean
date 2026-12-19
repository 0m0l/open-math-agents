import Mathlib

/-!
# A single good reduction can decrease the Mordell–Weil rank

Source: https://mathoverflow.net/questions/225213

This answers the direct rank comparison in the first question. The rank
over the residue function field at a prime of good reduction can be smaller
than the rank over the original function field.

Both curves come from the same Weierstrass equation over ℤ[t]. At the prime
(7) of ℤ[t], the residue field is 𝔽₇(t) and the reduced discriminant is
nonzero, so the equation has unit discriminant over ℤ[t] localized at (7).
The curve over ℚ(t) has nonconstant j-invariant.

The comment invoking preservation of canonical heights concerns reduction
of a smooth proper elliptic surface outside a finite set of primes.
-/

noncomputable section

namespace OMA.S_mo_225213

open Polynomial
open scoped Classical

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def integralModel : WeierstrassCurve ℤ[X] where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 42 * X ^ 3 + 7 * X ^ 2
  a₆ := 9 * X ^ 6 - 343 * X ^ 2

def coefficients (k : Type) [Field k] : ℤ[X] →+* RatFunc k :=
  (algebraMap k[X] (RatFunc k)).comp (Polynomial.mapRingHom (Int.castRingHom k))

abbrev rationalModel : WeierstrassCurve.Affine (RatFunc ℚ) :=
  integralModel.map (coefficients ℚ)

abbrev reducedModel : WeierstrassCurve.Affine (RatFunc (ZMod 7)) :=
  integralModel.map (coefficients (ZMod 7))

theorem main : rationalModel.Δ ≠ 0 ∧ reducedModel.Δ ≠ 0 ∧
    (∃ h : rationalModel.IsElliptic, letI := h;
      ∀ q : ℚ, rationalModel.j ≠ algebraMap ℚ (RatFunc ℚ) q) ∧
    Module.rank ℤ reducedModel.Point = 0 ∧ 0 < Module.rank ℤ rationalModel.Point := by
  sorry

end OMA.S_mo_225213
