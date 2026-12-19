import OMAReductions.R_oeis_a299439_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a299439_R1.H1 := by
  refine ⟨Fin.cons 4354 (Fin.cons 2 fun _ => 1), fun j => ?_, by simp [Fin.prod_univ_succ, Fin.sum_univ_succ]⟩
  cases j using Fin.cases with
  | zero => simp
  | succ i => cases i using Fin.cases <;> simp
