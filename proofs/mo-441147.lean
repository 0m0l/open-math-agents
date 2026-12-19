import OMAStatements.S_mo_441147
import Mathlib
open OMA.S_mo_441147 Matrix
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441147.main) := by
  intro h
  have := h 2 two_pos (fun s t => !![1 + s*t^2, s*t; t, 1]) (fun s t => !![1, -(s*t); -t, 1 + s*t^2]) (fun s t => ![s*t^2/2, t]) ![1,0] (fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop) (fun i => by fin_cases i <;> simp <;> fun_prop) (fun s t => by constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> ring) (by simp) (fun s t _ i => by fin_cases i <;> simp [dt, mulVec, dotProduct, mul_apply] <;> ring) 1 zero_le_one 0
  simp [ds, mulVec, dotProduct, mul_apply] at this
