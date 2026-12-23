import Mathlib

/-!
# A non-separable non-postliminal C*-algebra with injective `π ↦ ker π`

Source: MathOverflow question 352011, https://mathoverflow.net/questions/352011

For a postliminal (GCR) C*-algebra the map `π ↦ ker π` from unitary equivalence classes of
irreducible representations to their kernels is injective, and for separable C*-algebras the
converse holds (Glimm). The question asks: does there exist a non-separable non-postliminal
C*-algebra for which `π ↦ ker π` is injective? (It also asks whether such an algebra can be
simple; for a simple algebra injectivity means a unique irreducible representation up to
equivalence, which is Naimark's problem, so that refinement is not part of `main`.) Under
Jensen's diamond principle Akemann and Weaver constructed a counterexample to Naimark's problem,
which answers the question consistently; whether such an algebra exists in ZFC is open (the
second edition of Pedersen's book says the question remains mysterious). `main` states that such
an algebra exists.

Formalization. `A` is a (possibly non-unital) C*-algebra, `NonUnitalCStarAlgebra A`, and
non-separability is `¬ SeparableSpace A`. A representation on a complex Hilbert space `H` is a
non-unital star algebra homomorphism `π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`; it is irreducible if it is
nonzero and the only closed subspaces of `H` invariant under all `π a` are `⊥` and `⊤`. Two
representations are unitarily equivalent if a linear isometric isomorphism `U : H₁ ≃ₗᵢ[ℂ] H₂`
intertwines them. Injectivity of `π ↦ ker π` says that two irreducible representations with the
same kernel are unitarily equivalent. Hilbert spaces range over `Type`, which suffices since every
irreducible representation of `A : Type` is equivalent to one on a space in `Type`.
Postliminality uses Dixmier's definition (every nonzero quotient by a closed two-sided ideal has a
nonzero liminal closed ideal), translated without quotient algebras: for each closed two-sided
ideal `J ≠ ⊤` there is a closed two-sided ideal `I` with `J < I` such that `π a` is a compact
operator for every `a ∈ I` and every irreducible representation `π` of `A` vanishing on `J`. This
is equivalent because the irreducible representations of `A / J` are exactly the irreducible
representations of `A` vanishing on `J`, and an ideal `I / J` of `A / J` is liminal if and only if
every irreducible representation of `A / J` maps it into the compact operators (irreducible
representations of an ideal extend uniquely to irreducible representations of the algebra, and
those vanishing on the ideal map it to `0`).
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_352011

def IsIrreducible {A : Type} [NonUnitalCStarAlgebra A] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  (∃ a : A, π a ≠ 0) ∧
    ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ (a : A), ∀ x ∈ K, π a x ∈ K) →
      K = ⊥ ∨ K = ⊤

def KernelDeterminesIrreps (A : Type) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (H₁ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (H₂ : Type) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)),
    IsIrreducible π₁ → IsIrreducible π₂ → (∀ a : A, π₁ a = 0 ↔ π₂ a = 0) →
      ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (a : A) (x : H₁), U (π₁ a x) = π₂ a (U x)

def IsPostliminal (A : Type) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ J : TwoSidedIdeal A, IsClosed (J : Set A) → J ≠ ⊤ →
    ∃ I : TwoSidedIdeal A, IsClosed (I : Set A) ∧ J < I ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), IsIrreducible π → (∀ a ∈ J, π a = 0) →
          ∀ a ∈ I, IsCompactOperator (π a)

theorem main :
    ∃ (A : Type) (_ : NonUnitalCStarAlgebra A),
      ¬ TopologicalSpace.SeparableSpace A ∧ ¬ IsPostliminal A ∧ KernelDeterminesIrreps A := by
  sorry

end OMA.S_mo_352011
