import Mathlib
/-! # Relative homology in Fargues-Scholze paper
https://mathoverflow.net/questions/407652

For a slice presentation, inverse image is restriction along the projection from the over-category. Its left adjoint on sheaves is inclusion followed by left Kan extension and sheafification. -/
namespace OMA.S_mo_407652
open CategoryTheory CategoryTheory.Limits
universe u v w
theorem main : ∀ {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (U : C)
    (A : Type w) [Category.{v} A] [HasColimitsOfSize.{u,u} A] [HasWeakSheafify J A],
    Nonempty ((sheafToPresheaf (J.over U) A ⋙ (Over.forget U).op.lan ⋙ presheafToSheaf J A) ⊣
      (Over.forget U).sheafPushforwardContinuous A (J.over U) J) := by sorry
end OMA.S_mo_407652
