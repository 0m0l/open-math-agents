import OMAStatements.S_arxiv_2607_17210
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210.main := by
  intro V _ _ R α E X Y hX hY hXY
  simp only [OMA.S_arxiv_2607_17210.directionalCurvature, inner_add_left,
    inner_sub_left, real_inner_smul_left, real_inner_comm X Y, real_inner_comm X E, hX, hY,
    show ⟪Y, X⟫_ℝ = 0 by rw [real_inner_comm, hXY]]
  ring
  grind
