import OMAReductions.R_Erdos830_erdos_830_parts_i_R2
import Mathlib

/-! The pair (220, 284) is amicable: both divisor sums equal 504. -/

theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_i_R2.H1 := by
  refine ⟨(220, 284), ?_⟩
  simp only [Set.mem_setOf_eq]
  refine ⟨?_, ?_, by decide⟩
  · rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
