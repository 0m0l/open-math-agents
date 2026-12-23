import OMAReductions.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Credit: @bigdegenenergy

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_mo_244490 (Rotation)
open Matrix

theorem OMA.solution : OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro R i
  have h : R.val * R.valᵀ = 1 := by
    simpa only [Matrix.mem_orthogonalGroup_iff] using (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).1
  have hi := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M i i) h
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using hi
