import OMAReductions.R_mse_3099983_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3099983_R1_H1_R1_H2
end OMA.P_mse_3099983_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mse_3099983_R1_H1_R1.H2 := by
  intro U D hsq a ha b hb
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact ⟨u, by ring⟩
  · exact hsq u hu b hb
