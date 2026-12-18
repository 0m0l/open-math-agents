import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2
import Mathlib

/-! n = 2: the floor of 9/4 is 2, which is even. -/

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2.H1 := by
  refine ⟨2, ?_⟩
  simp only [Set.mem_setOf_eq]
  have h : ⌊(3 / 2 : ℝ) ^ 2⌋ = 2 := by
    rw [Int.floor_eq_iff]; norm_num
  rw [h]
  exact ⟨1, rfl⟩
