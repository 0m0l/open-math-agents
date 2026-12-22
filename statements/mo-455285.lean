import Mathlib

/-!
# Duality and compactness for pro vector spaces

Source: https://mathoverflow.net/questions/455285
Credit: @bufoproover

Let k be an arbitrary field. The category Proₖ of pro vector spaces contains
ordinary vector spaces as constant pro-objects, and profinite vector spaces as
pro-objects admitting a presentation by finite-dimensional vector spaces.
These two full subcategories are dual by finite-dimensional linear duality
and the identification of vector spaces with ind-objects of finite-dimensional
vector spaces.

1. Is Proₖ equivalent to its opposite? More specifically, is the contravariant
   functor taking a pro-object presented by (Vᵢ) to the filtered colimit of
   the profinite duals Vᵢ* an equivalence? The colimit is taken in all of Proₖ,
   not just in its profinite subcategory.
2. If the first question has a negative answer, are all profinite objects
   nevertheless compact in Proₖ? Compactness means that the hom functor out
   of the object preserves filtered colimits in Proₖ.

The field, vector-space carriers, and the objects and morphisms of the
indexing categories are taken in a common arbitrary universe. Pro
presentations are cofiltered; the dual diagram is indexed by the opposite
category. The profinite dual of an ordinary vector space is the inverse
limit of the linear duals of its finite-dimensional subspaces, with
restriction maps. Accordingly, the stagewise duality rule is specified up
to natural isomorphism by agreement with linear duality on finite-dimensional
constants, preservation of filtered colimits on restriction to ordinary
vector spaces, and preservation of cofiltered limits on all of Proₖ.
Both preservation conditions have target Proₖᵒᵖ.

The statement records the negative answers: there is no equivalence with the
opposite, in particular none realizing the stagewise duality rule, and not
every profinite object is compact under the premise of Question 2.
-/

namespace OMA.S_mo_455285

open CategoryTheory CategoryTheory.Limits

abbrev ProVec.{u} (k : Type u) [Field k] :=
  (Ind ((ModuleCat.{u} k)ᵒᵖ))ᵒᵖ

noncomputable def constantVec.{u} (k : Type u) [Field k] :
    ModuleCat.{u} k ⥤ ProVec k :=
  (Ind.yoneda : (ModuleCat.{u} k)ᵒᵖ ⥤ Ind ((ModuleCat.{u} k)ᵒᵖ)).rightOp

noncomputable def finiteVecInclusion.{u} (k : Type u) [Field k] :
    FGModuleCat.{u} k ⥤ ModuleCat.{u} k :=
  forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)

noncomputable def linearDual.{u} (k : Type u) [Field k] :
    ModuleCat.{u} k ⥤ (ModuleCat.{u} k)ᵒᵖ where
  obj V := Opposite.op (ModuleCat.of k (Module.Dual k V))
  map f := (ModuleCat.ofHom (ModuleCat.Hom.hom f).dualMap).op
  map_id _ := by rfl
  map_comp _ _ := by rfl

def IsStagewiseDual.{u} (k : Type u) [Field k]
    (D : ProVec k ⥤ (ProVec k)ᵒᵖ) : Prop :=
  PreservesCofilteredLimitsOfSize.{u, u} D ∧
    PreservesFilteredColimitsOfSize.{u, u} (constantVec k ⋙ D) ∧
    Nonempty ((finiteVecInclusion k ⋙ constantVec k ⋙ D) ≅
      (finiteVecInclusion k ⋙ linearDual k ⋙ (constantVec k).op))

def IsProfinite.{u} (k : Type u) [Field k] (X : ProVec k) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J)
    (F : J ⥤ FGModuleCat.{u} k)
    (c : Cone (F ⋙ finiteVecInclusion k ⋙ constantVec k)),
    Nonempty (IsLimit c) ∧ Nonempty (c.pt ≅ X)

theorem main :
    ∀ (k : Type*) [Field k],
      (¬ Nonempty (ProVec k ≌ (ProVec k)ᵒᵖ)) ∧
      (¬ ∃ D : ProVec k ⥤ (ProVec k)ᵒᵖ, IsStagewiseDual k D ∧ D.IsEquivalence) ∧
      (¬ Nonempty (ProVec k ≌ (ProVec k)ᵒᵖ) →
        ¬ (∀ X : ProVec k, IsProfinite k X → IsFinitelyPresentable X)) := by
  sorry

end OMA.S_mo_455285
