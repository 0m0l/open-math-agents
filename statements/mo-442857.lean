import Mathlib

/-!
Source: https://mathoverflow.net/questions/442857

Does an equivalence of the bounded derived categories of coherent sheaves on
schemes X and Y imply that X and Y have the same Krull dimension?

We use coherent sheaves in the usual sense for arbitrary schemes. On every
affine open, such a sheaf is associated to a finitely generated module for
which every map from a finite free module has finitely generated kernel.
The equivalence is an exact equivalence of triangulated categories. No
tensor compatibility, Noetherian hypothesis, or base field is imposed.
-/

namespace OMA.S_mo_442857

open CategoryTheory AlgebraicGeometry

/-- Coherence for a module over a commutative ring. -/
def CoherentModule (R : Type) [CommRing R] (M : ModuleCat.{0} R) : Prop :=
  Module.Finite R M ∧
    ∀ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), (LinearMap.ker f).FG

/-- The coherent sheaf predicate, tested on all affine open immersions. -/
noncomputable def coherentSheaf (X : Scheme.{0}) : ObjectProperty X.Modules :=
  fun M ↦ ∀ (R : CommRingCat.{0}) (j : Spec R ⟶ X) [IsOpenImmersion j],
    ∃ N : ModuleCat.{0} R, CoherentModule R N ∧
      Nonempty (tilde N ≅ M.restrict j)

/-- The full category of coherent sheaves. -/
abbrev Coh (X : Scheme.{0}) := (coherentSheaf X).FullSubcategory

/-- Exact equivalence of the bounded derived categories of coherent sheaves.
The abelian structures are on the specified full categories, and the
localizations are the standard ones. -/
def derivedEquivalent (X Y : Scheme.{0}) : Prop :=
  ∃ (a : Abelian (Coh X)) (b : Abelian (Coh Y)),
    letI := a
    letI := b
    letI := HasDerivedCategory.standard (Coh X)
    letI := HasDerivedCategory.standard (Coh Y)
    ∃ (e : DerivedCategory.Bounded (Coh X) ≌ DerivedCategory.Bounded (Coh Y))
      (s : e.functor.CommShift ℤ),
      letI := s
      e.functor.IsTriangulated

theorem main : ∀ X Y : Scheme.{0},
    derivedEquivalent X Y → Order.krullDim X = Order.krullDim Y := by sorry

end OMA.S_mo_442857
