import OMAStatements.S_arxiv_2102_07942
import Mathlib

open OMA.S_arxiv_2102_07942 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_07942.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals try (ext i; fin_cases i <;> simp [rhoc] <;> norm_num)
  intro ε η hε hη
  interval_cases ε <;> interval_cases η <;> decide
