import OMAStatements.S_arxiv_2610_03384
import Mathlib

open OMA.S_arxiv_2610_03384 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03384.main := by
  intro V _ _
  refine ⟨fun X => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun β X Y => ⟨?_, ?_, ?_⟩⟩
  iterate 6
    · funext i
      fin_cases i <;> simp [I₁, I₂, I₃]
  all_goals
    simp [metric, I₁, I₂, I₃, Fin.sum_univ_four]
    try ring
