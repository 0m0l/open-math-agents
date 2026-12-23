import Mathlib

/-!
# Dedekind finiteness of the bidual of an operator algebra

Source: https://mathoverflow.net/questions/410120 (Onur Oktay, edited question)
Credit: @destroy314

We take complex Banach spaces, as in the cited work on operator algebras.
The edit asks for an infinite-dimensional superreflexive hereditarily
indecomposable space X for which B(X) is Dedekind finite and the same holds
for its bidual. We use the first Arens product. The two products agree in
the superreflexive setting of the question.
-/

namespace OMA.S_mo_410120

noncomputable section

universe u

variable (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The equivalent uniformly convex renorming characterization of superreflexivity. -/
def Superreflexive : Prop :=
  ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y),
    UniformConvexSpace Y ∧ Nonempty (X ≃L[ℂ] Y)

/-- No closed subspace splits as a topological direct sum of two
infinite-dimensional closed subspaces. -/
def HereditarilyIndecomposable : Prop :=
  ∀ Y Z : Submodule ℂ X, IsClosed (Y : Set X) → IsClosed (Z : Set X) →
    Disjoint Y Z → IsClosed ((Y ⊔ Z : Submodule ℂ X) : Set X) →
    FiniteDimensional ℂ Y ∨ FiniteDimensional ℂ Z

variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]

/-- The continuous bilinear form (a,b) ↦ φ(ab). -/
def productForm (φ : StrongDual ℂ A) : A →L[ℂ] StrongDual ℂ A :=
  (ContinuousLinearMap.compL ℂ A A ℂ φ).comp (ContinuousLinearMap.mul ℂ A)

/-- The first Arens product evaluated at a functional φ,
with G acting on the b variable and F on the a variable. -/
def arensValue (F G : StrongDual ℂ (StrongDual ℂ A)) (φ : StrongDual ℂ A) : ℂ :=
  F (G.comp (productForm φ))

/-- The unit in the bidual is evaluation at the unit of A. -/
def BidualDedekindFinite (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] : Prop :=
  ∀ F G : StrongDual ℂ (StrongDual ℂ A),
    (∀ φ : StrongDual ℂ A, arensValue F G φ = φ 1) →
      ∀ φ : StrongDual ℂ A, arensValue G F φ = φ 1

theorem main :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E),
      ¬ FiniteDimensional ℂ E ∧ Superreflexive E ∧ HereditarilyIndecomposable E ∧
      IsDedekindFiniteMonoid (E →L[ℂ] E) ∧ BidualDedekindFinite (E →L[ℂ] E) := by
  sorry

end

end OMA.S_mo_410120
