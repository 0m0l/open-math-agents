import OMAReductions.R_Erdos1065_erdos_1065_parts_ii_R2
import Mathlib

/-! p = 7 = 2 * 3 + 1 with q = 3. -/

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_ii_R2.H1 := by
  refine ⟨7, ?_⟩
  simp only [Set.mem_setOf_eq]
  exact ⟨3, 1, 0, by norm_num, by norm_num, by norm_num⟩
