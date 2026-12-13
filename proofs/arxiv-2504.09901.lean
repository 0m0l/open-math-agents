import OMAStatements.S_arxiv_2504_09901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09901.main := by
  have hp := Real.pi_pos
  refine ⟨fun i => ![3, 1, 2, 3, 1, 1] i * Real.pi / 6,
    fun i => ![1, 2, 1, 2, 1, 1] i * Real.pi / 6,
    fun i => ![2, 3, 3, 1, 4, 4] i * Real.pi / 6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> first | positivity | ring
  all_goals simp
  all_goals ring
