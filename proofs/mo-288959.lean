import OMAStatements.S_mo_288959
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288959.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp Np ap P
    have h : (p:ℚ) ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · simp only [P, ap]; push_cast; ring
    · simp only [P, ap]; push_cast; field_simp; ring
  · intro p hp
    have h : (p:ℚ) ≠ 0 := by positivity
    refine ⟨?_, ?_, mul_one _⟩ <;> field_simp
  · intro p c N0 _
    push_cast; ring
  · intro K _ p a T hp hT
    field_simp
    ring
