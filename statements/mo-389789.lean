import Mathlib

/-!
Source: https://mathoverflow.net/questions/389789

Given the pro-representing system of pointed finite étale Galois covers of a connected
scheme, each transition morphism `f : Xⱼ ⟶ Xᵢ` induces a unique homomorphism
`Aut_X(Xⱼ) →* Aut_X(Xᵢ)` sending an automorphism `σ` to the automorphism `τ` such that
`f ≫ τ.hom = σ.hom ≫ f`. These homomorphisms respect identities and composition,
so they form an inverse system.

We use the Galois-category formulation. The lifts of the geometric point are modeled
by the fiber functor and the Galois covers by its pointed Galois objects. The restriction
to Galois covers is the one specified by the author in the comments.
-/

namespace OMA.S_mo_389789

open CategoryTheory CategoryTheory.PreGaloisCategory

universe u v w

theorem main :
    ∀ (C : Type u) [Category.{v} C] [GaloisCategory C]
      (F : C ⥤ FintypeCat.{w}) [FiberFunctor F],
    ∃! transition : ∀ {A B : PointedGaloisObject F}, (A ⟶ B) → Aut A.obj →* Aut B.obj,
      (∀ {A B : PointedGaloisObject F} (f : A ⟶ B) (σ : Aut A.obj),
        f.val ≫ (transition f σ).hom = σ.hom ≫ f.val) ∧
      (∀ A : PointedGaloisObject F, transition (𝟙 A) = MonoidHom.id (Aut A.obj)) ∧
      (∀ {A B D : PointedGaloisObject F} (f : A ⟶ B) (g : B ⟶ D),
        transition (f ≫ g) = (transition g).comp (transition f)) := by
  sorry

end OMA.S_mo_389789
