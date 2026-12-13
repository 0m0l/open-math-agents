import Mathlib

/-!
# Limits of presheaf categories along restriction functors

Source: https://mathoverflow.net/questions/394051

The asker considers a diagram `X : J ⥤ CAT` that factors through the presheaf functor
`Catᵒᵖ ⥤ CAT`, `A ↦ Â = (Aᵒᵖ ⥤ Set)`, `f ↦ f^*` (restriction along `f`), and asks which
hypotheses are needed for the conical limit of `X` in `CAT` to be computed as presheaves on the
colimit (in `Cat`) of the corresponding diagram of small categories.  They know the case of
products (presheaves on a coproduct) and expect some hypotheses to be needed.

Answer: no hypothesis at all is needed.  For every small diagram `D : J ⥤ Cat` of small
categories and every colimit cocone `c` of `D` in `Cat`, the cone of presheaf categories
`Â_c → Â_{D j}` (restriction along the colimit injections) is a limit cone in `CAT`, here
`Cat.{w, w + 1}` (locally small categories, whose objects may form a large type), which contains
the presheaf categories `Aᵒᵖ ⥤ Type w` of small categories `A : Cat.{w, w}`.  The limit is the
strict (1-categorical, conical) limit, exactly as in the question.  The reason is that
`[−, Set]` turns colimits of categories into limits of categories; the point to be checked is that
a colimit of small categories also has the universal property against the large category `Set`.

The diagram of the question is `D.op ⋙ psh`, indexed by `Jᵒᵖ`, where `psh` is the presheaf
functor defined below; `psh.mapCone c.op` is the cone with vertex `Â_c` and legs `(ι_j)^*`.
-/

namespace OMA.S_mo_394051

open CategoryTheory CategoryTheory.Limits Opposite

universe w

/-- The presheaf functor `Catᵒᵖ ⥤ CAT`: a small category `A` goes to the category of presheaves
`Aᵒᵖ ⥤ Type w`, and a functor `f : A ⥤ B` goes to the restriction functor `f^* : B̂ ⥤ Â`. -/
def psh : Cat.{w, w}ᵒᵖ ⥤ Cat.{w, w + 1} where
  obj A := Cat.of ((unop A : Cat.{w, w})ᵒᵖ ⥤ Type w)
  map f := ((Functor.whiskeringLeft _ _ (Type w)).obj f.unop.toFunctor.op).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- For every small diagram of small categories `D : J ⥤ Cat` and every colimit cocone `c` of
`D`, the presheaf categories form a limit cone: `Â_c` is the limit in `CAT` of the presheaf
categories `Â_{D j}` along the restriction functors. -/
theorem main : ∀ (J : Type w) [SmallCategory J] (D : J ⥤ Cat.{w, w}) (c : Cocone D),
    IsColimit c → Nonempty (IsLimit (psh.mapCone c.op)) := by
  sorry

end OMA.S_mo_394051
