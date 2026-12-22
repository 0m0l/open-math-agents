import Mathlib

/-!
# Quotients of the initial semiring

Source: https://mathoverflow.net/questions/167844

The final question asks whether the listed possibilities for an epimorphism
from the initial commutative semiring are exhaustive. They are not. The
initial map to the product of the rationals and the ring of integers modulo
two is an epimorphism. This product is not even a homomorphic image of a
localization of the naturals or of the integers.

Any two maps out of the product automatically agree on the natural numbers,
so the first clause expresses the epimorphism property using all commutative
semiring targets. The other clauses rule out the listed constructions by
ruling out surjections from all the relevant localizations. The general
classification of epimorphisms is left open here.

The comments link to the classical theory of solid rings. The proof works
directly in the category of commutative semirings.
-/

namespace OMA.S_mo_167844

theorem main :
    (∀ (S : Type) [CommSemiring S] (f g : (ℚ × ZMod 2) →+* S), f = g) ∧
    (∀ (M : Submonoid ℕ) (f : Localization M →+* (ℚ × ZMod 2)),
      ¬ Function.Surjective f) ∧
    (∀ (M : Submonoid ℤ) (f : Localization M →+* (ℚ × ZMod 2)),
      ¬ Function.Surjective f) := by
  sorry

end OMA.S_mo_167844
