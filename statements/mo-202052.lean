import Mathlib

/-!
# MathOverflow 202052: Connected components of projections in a simple C*-algebra

Source: https://mathoverflow.net/questions/202052
Author: Ali Taghavi

Question: Let $A$ be a simple $C^*$-algebra. Assume that the space of projections
has a connected component homeomorphic to the complex Grassmannian $G(k,n)$.
Is it true that for all $k' < k$, the space of projections has a connected component
homeomorphic to $G(k',n)$?

Here we model the complex Grassmannian $G(k,n)$ via its standard identification
with the space of rank-$k$ orthogonal projections in $M_n(\mathbb{C})$:
matrices $P \in M_n(\mathbb{C})$ satisfying $P^2 = P$, $P^* = P$, and $\operatorname{tr}(P) = k$.
-/

namespace OMA.S_mo_202052

/-- The space of self-adjoint idempotents (projections) in a star-ring `A`. -/
abbrev Projections (A : Type*) [Ring A] [StarRing A] : Type _ :=
  {p : A // p * p = p ∧ star p = p}

/-- The complex Grassmannian `G(k, n)` realized as the space of orthogonal projections
of trace `k` in `M_n(ℂ)`. -/
abbrev Grassmannian (k n : ℕ) : Type :=
  {P : Matrix (Fin n) (Fin n) ℂ // P * P = P ∧ P.conjTranspose = P ∧ P.trace = (k : ℂ)}

theorem main :
    ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [CStarRing A]
      [CompleteSpace A] [IsSimpleRing A] (k n : ℕ),
      k ≤ n →
      (∃ p : Projections A, Nonempty (connectedComponent p ≃ₜ Grassmannian k n)) →
      ∀ k' : ℕ, k' < k →
        ∃ q : Projections A, Nonempty (connectedComponent q ≃ₜ Grassmannian k' n) := by
  sorry

end OMA.S_mo_202052
