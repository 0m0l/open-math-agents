import OMAStatements.S_mo_420306
import Mathlib

open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_420306.main := by
  intro X Y _ _ f e h
  let g : X → X := fun x => e.symm ((e x).1, OMA.S_mo_420306.origin)
  have hg : ∀ x, f (g x) = OMA.S_mo_420306.origin := by
    intro x
    rw [← h (g x)]
    simp [g]
  have hgc : Continuous g :=
    e.symm.continuous.comp ((continuous_fst.comp e.continuous).prodMk continuous_const)
  let r : C(X, {x : X // f x = OMA.S_mo_420306.origin}) :=
    ⟨fun x => ⟨g x, hg x⟩, hgc.subtype_mk _⟩
  have hret : ∀ x : {x : X // f x = OMA.S_mo_420306.origin}, r x.val = x := by
    intro x
    apply Subtype.ext
    show e.symm ((e x.val).1, OMA.S_mo_420306.origin) = x.val
    have : ((e x.val).1, OMA.S_mo_420306.origin) = e x.val :=
      Prod.ext rfl (by rw [h]; exact x.2.symm)
    rw [this, e.symm_apply_apply]
  refine ⟨r, hret, ?_⟩
  intro H
  let i : C({x : X // f x = OMA.S_mo_420306.origin}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : TopCat.ofHom i ≫ TopCat.ofHom r = 𝟙 _ := by
    ext x
    exact congrArg Subtype.val (hret x)
  apply Function.LeftInverse.injective (g := H.map (TopCat.ofHom i).op)
  intro a
  unfold OMA.S_mo_420306.specialisation
  rw [← FunctorToTypes.map_comp_apply, ← op_comp, hcomp, op_id, FunctorToTypes.map_id_apply]
