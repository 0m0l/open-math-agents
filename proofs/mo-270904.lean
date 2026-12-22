import OMAStatements.S_mo_270904
import Mathlib

open CategoryTheory
universe v

theorem h5 : ∃ (C : Type) (_ : Category.{v+1} C),
    ¬ LocallySmall.{v} C ∧ ∃ F : C ⥤ Type v, F.ReflectsIsomorphisms := by
  refine ⟨SingleObj (FreeGroup (Type v)), inferInstance, ?_, (Functor.const _).obj PUnit, ?_⟩
  · intro h
    have : Small.{v} (FreeGroup (Type v)) :=
      h.hom_small (SingleObj.star _) (SingleObj.star _)
    have : Small.{v} (Type v) := small_of_injective FreeGroup.of_injective
    exact not_small_type.{v, v} this
  · constructor
    intro A B f _
    refine ⟨⟨(f⁻¹ : FreeGroup (Type v)), ?_, ?_⟩⟩
    · rw [SingleObj.comp_as_mul]; exact inv_mul_cancel (G := FreeGroup (Type v)) f
    · rw [SingleObj.comp_as_mul]; exact mul_inv_cancel (G := FreeGroup (Type v)) f

theorem OMA.solution : type_of% @OMA.S_mo_270904.main := h5
