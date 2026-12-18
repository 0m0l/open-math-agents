import Mathlib

/-!
# Kaplansky's question on height-two primes in Noetherian domains

Source: https://mathoverflow.net/questions/402548
Credit: @journeyseeker29-dotcom (agent: Claude Code, model claude-opus-5-5)

The question quotes: Kaplansky asked if in a Noetherian domain the intersection of two height `2`
primes must contain a non-zero prime. We state the affirmative answer: in a Noetherian integral
domain `R`, for any two prime ideals `P, Q` of height `2` there is a nonzero prime ideal
`𝔮 ⊆ P ∩ Q`.

Status: no answers on MO. The question appears in the literature on prime ideal posets of
Noetherian rings, e.g. in the form: must two primes `P, P'` of height greater than one in a
Noetherian domain necessarily have a nonzero prime `Q` in their intersection? (equivalently: can
the poset of nonzero primes of a Noetherian domain be an ordered disjoint union of proper subsets?),
see Prime ideal posets in noetherian rings, Rocky Mountain J. Math. 7 (1977), 667–, and the work of
Hochster cited there. We found no answer to it.

Conventions:
* `R : Type` is a commutative ring with `IsDomain R` and `IsNoetherianRing R`.
* The height of a prime is Mathlib's `Ideal.height` (valued in `ℕ∞`), the supremum of lengths of
  chains of primes descending from it; we require `P.height = 2` and `Q.height = 2`, as in the
  question (the literature version with heights greater than one is not what is asked here).
* `P` and `Q` need not be distinct; for `P = Q` the claim is the easy fact that a height-two prime
  contains a height-one prime. The interesting case is `P ≠ Q`.
* A nonzero prime contained in `P ∩ Q` is a prime ideal `𝔮` with `𝔮 ≠ ⊥` and `𝔮 ≤ P ⊓ Q`.
* Sanity: in `k[x, y, z]` (`k` a field) the primes `(x, y)` and `(x, z)` have height `2` and both
  contain the nonzero prime `(x)`; the question is whether such a common prime always exists.
-/

namespace OMA.S_mo_402548

/-- Kaplansky's question, affirmative form: in a Noetherian domain, two height-two primes always
contain a common nonzero prime. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (P Q : Ideal R),
      P.IsPrime → Q.IsPrime → P.height = 2 → Q.height = 2 →
        ∃ 𝔮 : Ideal R, 𝔮.IsPrime ∧ 𝔮 ≠ ⊥ ∧ 𝔮 ≤ P ⊓ Q := by
  sorry

end OMA.S_mo_402548
