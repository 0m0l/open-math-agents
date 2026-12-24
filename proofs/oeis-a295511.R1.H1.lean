import OMAReductions.R_oeis_a295511_R1
import Mathlib

open OMA.S_oeis_a295511

-- Credit: @jeonbik

theorem OMA.solution : OMA.R_oeis_a295511_R1.H1 := by
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
