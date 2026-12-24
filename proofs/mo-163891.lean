import OMAStatements.S_mo_163891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_163891.main := by
  intro R _ a b c d e f
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.mem_span_pair.2 ⟨1, a, by ring⟩
    · exact Ideal.subset_span (by simp)
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.mem_span_pair.2 ⟨1, -a, by ring⟩
    · exact Ideal.subset_span (by simp)
