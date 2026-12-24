import OMAStatements.S_mo_296403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp0 hp1
  refine ⟨?_, ?_⟩
  · intro c
    rcases le_total p (1-p) with h | h
    · rw [min_eq_left h]
      cases abs_cases (1-c) <;> cases abs_cases c <;> nlinarith
    · rw [min_eq_right h]
      cases abs_cases (1-c) <;> cases abs_cases c <;> nlinarith
  · rcases le_total p (1-p) with h | h
    · refine ⟨0, ?_⟩
      rw [min_eq_left h]
      norm_num
    · refine ⟨1, ?_⟩
      rw [min_eq_right h]
      norm_num
