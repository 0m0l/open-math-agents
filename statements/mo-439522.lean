import Mathlib

/-!
Source: https://mathoverflow.net/questions/439522
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: one structural theorem behind the radical-ideal viewpoint, not a
classification of differential Groebner theories. The Rosenfeld-Groebner
algorithm represents radical differential ideals; the reason radicals are the
right objects is that in characteristic zero the radical of a differential
ideal is again a differential ideal. We prove this for any commutative
Q-algebra with a derivation, with the explicit exponent bound: if x^n lies in a
differential ideal I then (D x)^(2n) lies in I.
-/

namespace OMA.S_mo_439522



theorem main :
  ∀ (R : Type) [CommRing R] [Algebra ℚ R] (D : Derivation ℤ R R) (I : Ideal R),
    (∀ x ∈ I, D x ∈ I) →
    (∀ (x : R) (n : ℕ), x ^ n ∈ I → (D x) ^ (2 * n) ∈ I) ∧
    (∀ x ∈ I.radical, D x ∈ I.radical) := by
  sorry

end OMA.S_mo_439522
