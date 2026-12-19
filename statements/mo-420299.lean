import Mathlib

/-!
# Eilenberg-Moore construction on morphisms of monads
Source: https://mathoverflow.net/questions/420299

The asker knows how a morphism of adjunctions induces a morphism of the associated monads, but does
not see how to go back: given a morphism of monads `(F, α)`, how does one build a morphism between
the Eilenberg-Moore adjunctions?

A morphism of monads from `T` on `C` to `T'` on `C'` is a functor `F : C ⥤ C'` with a natural
isomorphism `α : T' ∘ F ≅ F ∘ T` compatible with units and multiplications (`hη`, `hμ`).
The claim: there is a functor `Φ` on the Eilenberg-Moore categories (the action on 1-cells) and
natural isomorphisms `Γ`, `Ϝ` such that `(F, Φ, Ϝ, Γ)` is a morphism of adjunctions
`T.free ⊣ T.forget` to `T'.free ⊣ T'.forget` in the asker's sense: `Γ : F ∘ U ≅ U' ∘ Φ`,
`Ϝ : F' ∘ F ≅ Φ ∘ F_T` where `F_T`, `U` (resp. `F'`, `U'`) are the free and forgetful functors,
and `Γ` is the mate of `Ϝ` under the two adjunctions.
-/

namespace OMA.S_mo_420299

open CategoryTheory

universe v₁ v₂ u₁ u₂

theorem main : ∀ {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
    (T : Monad C) (T' : Monad C') (F : C ⥤ C')
    (α : F ⋙ T'.toFunctor ≅ T.toFunctor ⋙ F)
    (_hη : ∀ X : C, T'.η.app (F.obj X) ≫ α.hom.app X = F.map (T.η.app X))
    (_hμ : ∀ X : C, T'.μ.app (F.obj X) ≫ α.hom.app X =
      T'.map (α.hom.app X) ≫ α.hom.app (T.obj X) ≫ F.map (T.μ.app X)),
    ∃ (Φ : T.Algebra ⥤ T'.Algebra) (Γ : T.forget ⋙ F ≅ Φ ⋙ T'.forget)
      (Ϝ : F ⋙ T'.free ≅ T.free ⋙ Φ),
      ∀ d : T.Algebra, Γ.hom.app d =
        T'.adj.unit.app (F.obj (T.forget.obj d)) ≫
          T'.forget.map (Ϝ.hom.app (T.forget.obj d)) ≫
          T'.forget.map (Φ.map (T.adj.counit.app d)) := by
  sorry

end OMA.S_mo_420299
