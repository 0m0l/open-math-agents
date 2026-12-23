import Mathlib

/-!
# Derived completeness after passage to a quotient

Source: https://mathoverflow.net/questions/446795

The general question at the end of the post asks whether, for finitely generated ideals
`I, J` of a commutative ring `A` and an `(I + J)`-complete object `M` of `D(A)`,
the derived extension of scalars `M ⊗ᴸ_A A/I` is complete for the
image of `J` in `A/I`.

We represent objects of the unbounded derived category by K-projective cochain complexes,
so degreewise extension of scalars computes derived extension of scalars. For each element
of an ideal, derived completeness means that the derived inverse limit of its multiplication
tower vanishes. By the Milnor exact sequence and exactness of products of modules, this is
equivalent to the tower difference map being bijective on the product of copies of each
cohomology module.
-/

namespace OMA.S_mo_446795

open CategoryTheory

/-- The difference map on the product of the multiplication tower of a module. -/
def towerDifference {A N : Type*} [CommRing A] [AddCommGroup N] [Module A N]
    (a : A) (s : ℕ → N) : ℕ → N :=
  fun n => s n - a • s (n + 1)

/-- Derived completeness, expressed by the multiplication towers on cohomology. -/
def DerivedComplete {A : Type} [CommRing A] (I : Ideal A)
    (P : CochainComplex (ModuleCat.{0} A) ℤ) : Prop :=
  ∀ a ∈ I, ∀ k : ℤ,
    Function.Bijective (towerDifference (N := P.homology k) a)

/-- Degreewise scalar extension on a K-projective representative computes the derived tensor. -/
noncomputable def quotientBaseChange {A : Type} [CommRing A] (I : Ideal A)
    (P : CochainComplex (ModuleCat.{0} A) ℤ) :
    CochainComplex (ModuleCat.{0} (A ⧸ I)) ℤ :=
  ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P

theorem main : ∀ (A : Type) [CommRing A] (I J : Ideal A)
    (_ : (I : Submodule A A).FG) (_ : (J : Submodule A A).FG)
    (P : CochainComplex (ModuleCat.{0} A) ℤ) (_ : P.IsKProjective),
    DerivedComplete (I ⊔ J) P →
    DerivedComplete (J.map (Ideal.Quotient.mk I)) (quotientBaseChange I P) := by
  sorry

end OMA.S_mo_446795
