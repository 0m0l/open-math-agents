import OMAReductions.R_Erdos810_erdos_810_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R1_H2_R1.H1 := by
  rintro ⟨C, K, hC, h⟩
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨1 / C, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨G, color, hE, hcol⟩ := h k hk
  refine ⟨G, color, ?_, hcol⟩
  have hE' : ((2 ^ (2 * k) : ℕ) : ℝ) ≤ (C : ℝ) * (G.edgeSet.ncard : ℝ) := by exact_mod_cast hE
  have hpow : (((2 ^ k : ℕ) : ℝ)) ^ 2 = ((2 ^ (2 * k) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hpow, div_mul_eq_mul_div, one_mul, div_le_iff₀ hC0]
  linarith
