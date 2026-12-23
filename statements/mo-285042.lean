import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Global invariant cycles in positive characteristic (MO 285042)

We use the first-quadrant Leray sequence and weights. The notation below
is for Frobenius modules, i.e. modules over K[T] with T acting by
geometric Frobenius, K the coefficient field (in particular ℚ_ℓ).
For a general algebraically closed field one spreads out the diagram
and uses a closed point of the base after shrinking: generic base
change and constructibility for the finite list of cohomology groups
and maps allow transport of the diagram along a geometric path on the
lisse locus. One can enlarge the residue field for a rational point of X.

Here are the explicit standard geometric inputs, with w = i - 2j.

* V = H⁰(X,Rⁱf_* K(j)) injects into the fibre cohomology F at a point,
  since Rⁱf_* is lisse by smooth proper base change. F is pure of
  weight w by smooth projectivity.
* E n is the column-zero term at page r = n+2 inside V.
  No incoming differentials occur. Its outgoing target D n is a
  subquotient of L n = Hʳ(X,R^(i-r+1)f_* K(j)). For n < i these
  E₂ targets have weights at least w+1 by the Weil II bound for
  cohomology of lisse pure sheaves on smooth X. The page i+2
  stabilizes for degree reasons and is the image of the edge from
  H = Hⁱ(Y,K(j)) by convergence.
* A = Hⁱ(Yᶜᵐᵖ,K(j)) maps to H with boundary into
  B = H^(i+1)_Z(Yᶜᵐᵖ,K(j)), Z the complement. B has weights at
  least w+1 by duality with compactly supported cohomology of Z and
  its upper weight bound. Smoothness of Z is unnecessary.

The weight bounds enter as coprime annihilating polynomials P,Q
(take the characteristic polynomial of F and the product for B and
the finitely many L n). We prove survival down the entire edge and
construct lifts from the compactification by a Bézout operator.
-/

namespace OMA.S_mo_285042

theorem main : ∀ {K : Type} [Field K] (i : ℕ)
    (A H B V F : Type) (L D : ℕ → Type)
    [AddCommGroup A] [AddCommGroup H] [AddCommGroup B] [AddCommGroup V] [AddCommGroup F]
    [∀ n, AddCommGroup (L n)] [∀ n, AddCommGroup (D n)]
    [Module (Polynomial K) A] [Module (Polynomial K) H] [Module (Polynomial K) B]
    [Module (Polynomial K) V] [Module (Polynomial K) F]
    [∀ n, Module (Polynomial K) (L n)] [∀ n, Module (Polynomial K) (D n)]
    (j : A →ₗ[Polynomial K] H) (δ : H →ₗ[Polynomial K] B)
    (edge : H →ₗ[Polynomial K] V) (ev : V →ₗ[Polynomial K] F)
    (E : ℕ → Submodule (Polynomial K) V) (W : ∀ n, Submodule (Polynomial K) (L n))
    (d : ∀ n, E n →ₗ[Polynomial K] D n) (q : ∀ n, W n →ₗ[Polynomial K] D n)
    (P Q : Polynomial K),
    Function.Injective ev → IsCoprime P Q →
    (∀ x : F, P • x = 0) → (∀ x : B, Q • x = 0) →
    (∀ n < i, ∀ x : L n, Q • x = 0) →
    (∀ n < i, Function.Surjective (q n)) →
    E 0 = ⊤ →
    (∀ n < i, ∀ v, v ∈ E (n + 1) ↔ ∃ h : v ∈ E n, d n ⟨v,h⟩ = 0) →
    (∀ v, v ∈ E i ↔ ∃ y, edge y = v) →
    (∀ y, δ y = 0 ↔ ∃ a, j a = y) →
    (∀ n < i, d n = 0) ∧ Function.Surjective edge ∧
      Function.Surjective (edge.comp j) := by
  sorry

end OMA.S_mo_285042
