import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Opposites

/-!
# MathOverflow 466652: What are the categories of IND and PRO schemes?

Source: https://mathoverflow.net/questions/466652

The category of ind-schemes is the ind-completion `Ind Scheme.{0}` (realized as the full
subcategory of presheaves `Scheme.{0}ᵒᵖ ⥤ Type 0` given by small filtered colimits of
representables), and the category of pro-schemes is the pro-completion `(Ind Scheme.{0}ᵒᵖ)ᵒᵖ`.
Both receive fully faithful embeddings from `Scheme.{0}`, admit all small filtered colimits
(respectively cofiltered limits), and strictly extend `Scheme.{0}`: neither `Ind Scheme.{0}`
nor `(Ind Scheme.{0}ᵒᵖ)ᵒᵖ` is contained in the essential image of schemes (witnessed
respectively by the formal affine line `Spf ℚ[[t]] = colim_n Spec(ℚ[t]/(t^{n+1}))` and by
the pro-affine scheme `lim_n Spec(ℤ[X])` along `X ↦ X^2`).
-/

namespace OMA.S_mo_466652

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

/-- The categories of ind-schemes `Ind Scheme.{0}` and pro-schemes `(Ind Scheme.{0}ᵒᵖ)ᵒᵖ`:
1. `Scheme.{0}` embeds fully faithfully into `Ind Scheme.{0}`, `Ind Scheme.{0}` embeds fully
   faithfully into presheaves `Scheme.{0}ᵒᵖ ⥤ Type 0`, and `Ind Scheme.{0}` has all small
   filtered colimits.
2. `Scheme.{0}` embeds fully faithfully into `(Ind Scheme.{0}ᵒᵖ)ᵒᵖ`, and `(Ind Scheme.{0}ᵒᵖ)ᵒᵖ`
   has all small cofiltered limits.
3. There exists an ind-scheme not isomorphic to any scheme under `Ind.yoneda`.
4. There exists a pro-scheme not isomorphic to any scheme under `(Ind.yoneda).rightOp`. -/
theorem main :
    (Nonempty (Ind.yoneda (C := Scheme.{0})).FullyFaithful ∧
      Nonempty (Ind.inclusion Scheme.{0}).FullyFaithful ∧
      HasFilteredColimits (Ind Scheme.{0})) ∧
    (Nonempty (Ind.yoneda (C := Scheme.{0}ᵒᵖ)).rightOp.FullyFaithful ∧
      HasCofilteredLimits (Ind Scheme.{0}ᵒᵖ)ᵒᵖ) ∧
    (∃ X : Ind Scheme.{0}, ∀ Y : Scheme.{0}, IsEmpty (Ind.yoneda.obj Y ≅ X)) ∧
    (∃ P : (Ind Scheme.{0}ᵒᵖ)ᵒᵖ, ∀ Y : Scheme.{0},
      IsEmpty ((Ind.yoneda (C := Scheme.{0}ᵒᵖ)).rightOp.obj Y ≅ P)) := by
  sorry

end OMA.S_mo_466652
