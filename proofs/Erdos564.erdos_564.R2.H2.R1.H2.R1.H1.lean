import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1_H2_R1
import Mathlib

/-! A linear bound `k ≤ C l` with `C ≥ 1` gives `(1 / C) k ≤ l` for all `k ≥ K`. -/

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1.H1 := by
  rintro ⟨C, K, hC, h⟩
  have hC0 : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  refine ⟨1 / C, div_pos one_pos hC0, Filter.eventually_atTop.2 ⟨K, fun k hk m hm => ?_⟩⟩
  obtain ⟨l, hl, hf⟩ := h k hk m hm
  refine ⟨l, ?_, hf⟩
  have hl' : (k : ℝ) ≤ C * l := by exact_mod_cast hl
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC0]
  linarith
