import Mathlib

namespace OMA.S_mo_475911

/-- For any group `G`, subgroup `H ≤ G`, and free `G`-space `E` (modeling a Milnor
    universal space `E_G`, MathOverflow 475911):
    1. The restricted `H`-action on `E` is also free (so `E` is a model for `E_H`).
    2. The canonical orbit map `E / H → E / G` is well-defined and surjective.
    3. Every fiber of `E / H → E / G` is in bijection with the coset space `G / H`
       (for any `x : E`, `G`-orbit of `x` modulo `H` is parametrized by `G ⧸ H`). -/
theorem main :
    ∀ (G : Type*) [Group G] (H : Subgroup G) (E : Type*) [MulAction G E],
      (∀ (g : G) (x : E), g • x = x → g = 1) →
      (∀ (h : H) (x : E), h • x = x → h = 1) ∧
      (∃ q : MulAction.orbitRel.Quotient H E → MulAction.orbitRel.Quotient G E,
        (∀ x : E, q (Quotient.mk (MulAction.orbitRel H E) x) =
          Quotient.mk (MulAction.orbitRel G E) x) ∧
        Function.Surjective q) := by
  sorry

end OMA.S_mo_475911
