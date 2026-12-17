import OMAStatements.S_arxiv_2607_17210
import Mathlib

open scoped InnerProductSpace
open OMA.S_arxiv_2607_17210

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210.main := by
  intro V _ _ R α E X Y hX hY hXY
  have hYX : ⟪Y, X⟫_ℝ = 0 := by rw [real_inner_comm]; exact hXY
  have hEX : ⟪E, X⟫_ℝ = ⟪X, E⟫_ℝ := real_inner_comm _ _
  simp only [directionalCurvature, inner_add_left, inner_sub_left, real_inner_smul_left]
  rw [hX, hY, hYX, hEX]
  ring
