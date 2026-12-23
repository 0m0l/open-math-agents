import Mathlib

/-!
# Serre duality and cluster categories

Source: https://mathoverflow.net/questions/265071/serre-duality-and-cluster-categories

The mathematical question is whether one can drop the linear dual in
`Hom(X, Y[1]) ≅ D Hom(Y, τ X)`. In the usual Hom-finite, k-linear setting,
where `X ↦ (τ X)[1]` is a Serre functor, this is a natural linear isomorphism
in both variables. There is also a pointwise linear isomorphism with
`Hom(Y, τ X)` itself, as Matthew Pressland notes in the comments.
The undualized Hom has the opposite variance in each variable, so it
cannot replace the dualized Hom in this natural isomorphism.

We state the naturality of the dualized isomorphism by evaluation on
morphisms. The other questions in the post ask for motivation for Serre
duality and for defining the cluster category as an orbit category.
-/

open CategoryTheory

namespace OMA.S_mo_265071

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C]

/-- Serre duality for `S`, with naturality written as an identity of pairings. -/
structure SerreDuality (S : C ⥤ C) where
  pairing : ∀ X Z : C, (X ⟶ Z) ≃ₗ[k] Module.Dual k (Z ⟶ S.obj X)
  natural : ∀ {X X' Z Z' : C} (a : X' ⟶ X) (b : Z ⟶ Z')
    (f : X ⟶ Z) (g : Z' ⟶ S.obj X'),
      pairing X' Z' (a ≫ f ≫ b) g = pairing X Z f (b ≫ g ≫ S.map a)

theorem main : ∀ (shift tau : C ≌ C)
    [shift.functor.Additive] [shift.functor.Linear k]
    (finiteHom : ∀ X Y : C, FiniteDimensional k (X ⟶ Y))
    (serre : SerreDuality k (tau.functor ⋙ shift.functor)),
    (∃ pairing : ∀ X Y : C,
        (X ⟶ shift.functor.obj Y) ≃ₗ[k] Module.Dual k (Y ⟶ tau.functor.obj X),
      ∀ {X X' Y Y' : C} (a : X' ⟶ X) (b : Y ⟶ Y')
          (f : X ⟶ shift.functor.obj Y) (g : Y' ⟶ tau.functor.obj X'),
        pairing X' Y' (a ≫ f ≫ shift.functor.map b) g =
          pairing X Y f (b ≫ g ≫ tau.functor.map a)) ∧
    (∀ X Y : C, Nonempty
      ((X ⟶ shift.functor.obj Y) ≃ₗ[k] (Y ⟶ tau.functor.obj X))) := by
  sorry

end OMA.S_mo_265071
