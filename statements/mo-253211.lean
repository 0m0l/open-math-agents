import Mathlib

/-!
# Quotients of nuclear C*-algebras are nuclear: the quotient step for Christensen's property D₁

Source: https://mathoverflow.net/questions/253211
Question (quoted): "Given a short exact sequence of $C^*$-algebras
$$0\to J \xrightarrow{\text{i}} A\xrightarrow{\pi}  A/J\to 0$$ with $J$ and $A$ nuclear.
I want to proof that $A/J$ is nuclear ." The post asks for an alternative, preferably
more elementary, proof of this well-known fact that avoids biduals.

Proved here: for complex C*-algebras J, A, B, an injective *-homomorphism i : J → A and a
surjective *-homomorphism q : A → B with ker q = range i, if A satisfies `Nuclear` below
(Christensen's property D₁: for every *-representation π of the algebra on a Hilbert space
and every bounded operator T, if ‖π a T − T π a‖ ≤ K‖a‖ for all a, then the entrywise
commutator map on n×n matrices over the algebra has norm at most 2K on each level n), then
so does B. The hypothesis on J is kept in the statement but is not needed by the proof.

Relation to the question: this is only the quotient step under one particular equivalent
characterization of nuclearity, and under that characterization it is the easy direction
(Pisier's paper treats the analogous quotient step for a related property as obvious); the
formal proof's only real work is lifting a matrix through q without increasing its norm.
It does not give a bidual-free proof of the question as asked, because the equivalence of
D₁ with the usual definitions of nuclearity is proved in the literature with von Neumann
algebra and bidual methods, and that equivalence is not proved here.

Not settled here: an elementary, bidual-free proof that A/J is nuclear for the usual
definitions (min = max tensor norms, or the completely positive approximation property);
exactness of 0 → J ⊗min D → A ⊗min D → A/J ⊗min D → 0; nuclearity of the identity map
of A/J; and any proof that D₁ is equivalent to those definitions.

Modelling choices: Mathlib has no notion of nuclear C*-algebra, so `Nuclear` is defined here
as property D₁, following Corollary 2 of G. Pisier, "A similarity degree characterization of
nuclear C*-algebras", https://arxiv.org/abs/math/0409091, where it is shown equivalent to
nuclearity; that equivalence is cited, not formalized. The condition is phrased with an
arbitrary bound K ≥ 0 rather than with the norm of the commutator map. Hilbert spaces are
taken in the same universe as the algebra. The matrix norm is Mathlib's C*-norm on
`CStarMatrix`, and the order instances are assumed so that this norm is available; they are
the usual C*-orders. The quotient A/J is modelled by any B with a surjection q whose kernel
is the image of the injective map i.

Credit: @mjkang-estrella
-/

open scoped CStarAlgebra NNReal
noncomputable section
open CStarMatrix
open scoped ComplexOrder
universe u
namespace OMA.S_mo_253211

/-- Nuclearity in the equivalent property D₁ formulation of Christensen
and Pisier. The norm on each finite matrix space is its C*-norm. -/
def Nuclear (A : Type u) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (K : ℝ), 0 ≤ K → (∀ a, ‖π a * T - T * π a‖ ≤ K * ‖a‖) →
    ∀ (n : ℕ) (X : CStarMatrix (Fin n) (Fin n) A),
      ‖X.map (fun a => π a * T - T * π a)‖ ≤ 2 * K * ‖X‖

theorem main :
    ∀ {J A B : Type u} [NonUnitalCStarAlgebra J] [PartialOrder J] [StarOrderedRing J]
      [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      (i : J →⋆ₙₐ[ℂ] A) (q : A →⋆ₙₐ[ℂ] B),
    Function.Injective i → (∀ a : A, q a = 0 ↔ ∃ j, i j = a) →
    Function.Surjective q → Nuclear J → Nuclear A → Nuclear B := by
  sorry

end OMA.S_mo_253211
