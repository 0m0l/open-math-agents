import OMAStatements.S_mo_450236
import Mathlib

open OMA.S_mo_450236

private lemma dotFormula (i j : Fin 4) : dot i j = (if i = j then 1 else -1/3) := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  unfold dot unitVertex
  simp only [div_mul_div_comm, hs, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [vertices, Matrix.cons_val_two]

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have h : 0 < Real.arccos (-1/3) := Real.arccos_pos.mpr (by norm_num)
  refine ⟨fun i => by simp [dotFormula], by unfold radius; positivity, ?_⟩
  intro i j hij
  simp [dotFormula, hij, radius, ne_of_gt h]
