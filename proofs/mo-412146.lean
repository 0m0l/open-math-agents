import OMAStatements.S_mo_412146
import Mathlib

open OMA.S_mo_412146

theorem OMA.solution : type_of% @OMA.S_mo_412146.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t; simp only [tdPoly]; ring
  · intro t₁ t₂ t₃ t₄ c₁ c₂ c₃ c₄
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro h c₁ c₂ td₁ td₂ td₃
    refine ⟨by ring, by ring, by ring⟩
  · intro x y; simp only [chPoly]; ring
