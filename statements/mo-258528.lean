import Mathlib

namespace OMA.S_mo_258528

open CategoryTheory CategoryTheory.Limits

/-- In the 1-categorical case of the tangent category / Grothendieck construction question:
for any small category `C` with pullbacks, base change `Over.pullback f : Over Y ⥤ Over X`
preserves all limits (in particular finite products, so it lifts to abelian group objects /
Beck modules in the slice categories `Over X`) and is pseudofunctorial (preserving identities
and compositions up to natural isomorphism). -/
theorem main :
    ∀ (C : Type) [SmallCategory C] [HasPullbacks C],
      (∀ {X Y : C} (f : X ⟶ Y), Nonempty (PreservesLimits (Over.pullback f))) ∧
      (∀ (X : C), Nonempty (Over.pullback (𝟙 X) ≅ 𝟭 (Over X))) ∧
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
        Nonempty (Over.pullback (f ≫ g) ≅ Over.pullback g ⋙ Over.pullback f)) := by
  sorry

end OMA.S_mo_258528
