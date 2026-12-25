import OMAStatements.S_mo_435249
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435249.main := by
  intro R _ n₁ n₂
  refine ⟨?_, ?_, ?_⟩
  · intro A₁ A₂ D₁ D₂ B₁ B₂
    refine ⟨?_, Matrix.det_fromBlocks_zero₂₁ A₁ B₁ D₁⟩
    rw [Matrix.fromBlocks_multiply]
    simp
  · intro B₁ B₂
    refine ⟨?_, by rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]⟩
    rw [Matrix.fromBlocks_multiply]
    simp [add_comm]
  · intro A Ai D Di B hA hD
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hA, hD]
