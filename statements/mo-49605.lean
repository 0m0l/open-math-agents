import Mathlib

/-!
# Algebraic coordinates for rigid parts of spherical codes

Randall, MathOverflow 49605. https://mathoverflow.net/questions/49605
The assertion is from Section 4.2 of Jeffrey Wang's paper https://arxiv.org/abs/0805.0776v2.

We record a labeled configuration up to orthogonal transformations by its Gram matrix.
A positive semidefinite matrix of rank at most `d` with unit diagonal represents points
on the unit sphere in `ℝ^d`. The contact graph records which pairs achieve the largest
inner product `u`, corresponding to the shortest distance. Requiring a contact and
`u < 1` ensures that this maximum is attained by distinct points. A rigid collection of
points has a locally constant restricted Gram matrix as the code and `u` vary with the
contact graph fixed. This includes a rigid full configuration. The conclusion gives
one number field for the coordinates of the rigid collection, with a choice of
orthonormal frame. It includes `u` in that field when `u` is locally constant as well.
-/

namespace OMA.S_mo_49605

open scoped BigOperators Topology

def contactData (d m : ℕ) (E : SimpleGraph (Fin m)) : Set (Matrix (Fin m) (Fin m) ℝ × ℝ) :=
  {p | p.1.PosSemidef ∧ p.1.rank ≤ d ∧ (∀ i, p.1 i i = 1) ∧ p.2 < 1 ∧
    (∃ i j, E.Adj i j) ∧ ∀ i j, i ≠ j →
      (E.Adj i j → p.1 i j = p.2) ∧ (¬ E.Adj i j → p.1 i j < p.2)}

theorem main :
    ∀ (d m : ℕ) (E : SimpleGraph (Fin m)) (p : Matrix (Fin m) (Fin m) ℝ × ℝ)
      (rigid : Finset (Fin m)),
      p ∈ contactData d m E → rigid.Nonempty →
      (∀ᶠ q in 𝓝[contactData d m E] p, ∀ i ∈ rigid, ∀ j ∈ rigid, q.1 i j = p.1 i j) →
      ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧
        ((∀ᶠ q in 𝓝[contactData d m E] p, q.2 = p.2) → p.2 ∈ K) ∧
        ∃ x : rigid → Fin d → K,
          ∀ i j, (∑ k, (x i k : ℝ) * (x j k : ℝ)) = p.1 i j := by
  sorry

end OMA.S_mo_49605
