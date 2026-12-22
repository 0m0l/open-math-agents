import Mathlib

/-!
# Mapping cones are functorial under a vanishing condition
Source: https://mathoverflow.net/questions/442083
Let `F G : T₁ ⥤ T₂` be functors to a pretriangulated category with a natural transformation
`α : F ⟶ G`.  The asker asks under which conditions the objectwise cone `H A = Cone (F A ⟶ G A)`
can be made into a functor (with natural maps `G ⟶ H ⟶ F⟦1⟧` forming distinguished triangles
objectwise).  The claim: it suffices that `Hom (Cone (α_A), G B) = 0` for all `A B`
(this is the vanishing used in the asker's example `id ⟶ j_* j^*`, where
`Hom (C A, j_* j^* B) = Hom (j^* C A, j^* B) = 0`).
-/

universe u v u' v'

namespace OMA.S_mo_442083

open CategoryTheory Limits Pretriangulated

theorem main : ∀ (T₁ : Type u) [Category.{v} T₁] (T₂ : Type u') [Category.{v'} T₂]
    [Preadditive T₂] [HasZeroObject T₂] [HasShift T₂ ℤ]
    [∀ n : ℤ, (shiftFunctor T₂ n).Additive] [Pretriangulated T₂]
    (F G : T₁ ⥤ T₂) (α : F ⟶ G),
    (∀ (A B : T₁) (Z : T₂) (β : G.obj A ⟶ Z)
        (γ : Z ⟶ (shiftFunctor T₂ (1 : ℤ)).obj (F.obj A)),
        Triangle.mk (α.app A) β γ ∈ distTriang T₂ → ∀ f : Z ⟶ G.obj B, f = 0) →
    ∃ (H : T₁ ⥤ T₂) (β : G ⟶ H) (γ : H ⟶ F ⋙ shiftFunctor T₂ (1 : ℤ)),
      ∀ A : T₁, Triangle.mk (α.app A) (β.app A) (γ.app A) ∈ distTriang T₂ := by
  sorry

end OMA.S_mo_442083
