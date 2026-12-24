import OMAStatements.S_mo_405211
import Mathlib.Tactic.Abel

open OMA.S_mo_405211

theorem OMA.solution : type_of% @OMA.S_mo_405211.main := by
  constructor
  · intro G A _ _ f ⟨g₁, g₂, g₃⟩
    simp only [d2, d1, mul_assoc]
    abel
  · intro G A _ _ _ _ _ _
    constructor
    · intro f hf
      unfold d1
      fun_prop
    · intro c hc
      unfold d2
      fun_prop
