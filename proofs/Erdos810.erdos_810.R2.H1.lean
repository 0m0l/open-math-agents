import OMAReductions.R_Erdos810_erdos_810_R2
import Mathlib

namespace Erdos810R2H1

open Filter

private theorem solve_H1 : OMA.R_Erdos810_erdos_810_R2.H1 := by
  rintro ⟨m, hm⟩
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [hm] with n ⟨G, color, hbound, hcol⟩
  refine ⟨G, color, ?_, hcol⟩
  have hreal : (n : ℝ) ^ 2 ≤ ((m : ℝ) + 1) * (G.edgeSet.ncard : ℝ) := by
    have h1 : ((n ^ 2 : ℕ) : ℝ) ≤ (((m + 1) * G.edgeSet.ncard : ℕ) : ℝ) := by
      exact_mod_cast hbound
    push_cast at h1
    exact h1
  rw [one_div_mul_eq_div, div_le_iff₀ hm1_pos]
  linarith

end Erdos810R2H1

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R2.H1 :=
  Erdos810R2H1.solve_H1
