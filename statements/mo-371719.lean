import Mathlib

/-!
# Question about Zariski cancelation problem

Source: https://mathoverflow.net/questions/371719

The question asks whether a presentation of the rational polynomial ring in
`n` variables as a polynomial ring in `n - 1` variables over a commutative
ring `A` forces `A` to be isomorphic to the rational polynomial ring in
one variable. The answer is yes for every positive `n`.

We write `n = m + 1` and express the given equality as a ring isomorphism.
The rational algebra structure on `A` is induced by the presentation,
so the statement uses ring isomorphisms and does not assume an algebra
structure on `A` separately.

KNOWN. This is the rational case of Corollary 2.8 of Abhyankar, Heinzer,
and Eakin, *On the uniqueness of the coefficient ring in a polynomial ring*,
J. Algebra 23 (1972), 310–342. Section 2.6 gives the normal subalgebra result
used in the corollary. https://doi.org/10.1016/0021-8693(72)90134-2
-/

namespace OMA.S_mo_371719

theorem main :
    ∀ (m : ℕ) (A : Type*) [CommRing A],
      (MvPolynomial (Fin m) A ≃+* MvPolynomial (Fin (m + 1)) ℚ) →
      Nonempty (A ≃+* Polynomial ℚ) := by
  sorry

end OMA.S_mo_371719
