import Mathlib

/-!
# When two non-equivalent binary forms primitively represent the same infinite subset

Source: https://mathoverflow.net/questions/243357
Credit: @jaredwilder

READING CHOICES:
- The source asks for conditions permitting an infinite common set of primitively represented values of binary forms.
- We formalize the concrete quartic example supplied in the question's comments, using exactly its two ordered coefficient vectors.
- A primitive representation by a form on integers means an integer pair satisfying IsCoprime and the stated form evaluation.
- The theorem asserts infinitude of the intersection of primitive value sets. It does not claim a classification of all pairs of binary forms.
- The comments also assert irreducibility and inequivalence of this example; neither additional assertion is silently taken as a hypothesis or conclusion here.
-/

namespace OMA.S_mo_243357

def F (x y : ℤ) : ℤ :=
  2401*x^4 + 98*x^3*y + 3*x^2*y^2 + 4*x*y^3 + 5*y^4

def G (x y : ℤ) : ℤ :=
  x^4 + 2*x^3*y + 3*x^2*y^2 + 196*x*y^3 + 12005*y^4

def PrimitivelyRep (H : ℤ → ℤ → ℤ) (n : ℤ) : Prop :=
  ∃ x y : ℤ, IsCoprime x y ∧ H x y = n

/-- The two quartics from the source's example primitively represent infinitely many common integer values. -/
theorem main :
    Set.Infinite {n : ℤ | PrimitivelyRep F n ∧ PrimitivelyRep G n} := by
  sorry

end OMA.S_mo_243357
