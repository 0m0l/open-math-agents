import OMAStatements.S_mo_412146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412146.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t; unfold OMA.S_mo_412146.tdPoly; ring
  · intro t₁ t₂ t₃ t₄
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro h c₁ c₂
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro x y; unfold OMA.S_mo_412146.chPoly; ring
