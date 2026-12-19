import OMAStatements.S_mo_429175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  by_cases h : A 0 0 = 0 ∧ B 0 0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, Pi.single 0 1, ?_, ?_⟩
    · intro h0; have := congrFun h0 0; simp at this
    · simp [Pi.single_apply, h.1]
  · refine ⟨B 0 0, A 0 0, ?_, Pi.single 0 1, ?_, ?_⟩
    · tauto
    · intro h0; have := congrFun h0 0; simp at this
    · simp [Pi.single_apply]; ring
