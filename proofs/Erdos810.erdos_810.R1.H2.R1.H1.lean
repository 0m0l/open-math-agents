import OMAReductions.R_Erdos810_erdos_810_R1_H2_R1

open Filter
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos810_erdos_810_R1_H2_R1.H1 := by
  rintro ⟨C, K, hC1, hK⟩
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  refine ⟨1 / (C : ℝ), one_div_pos.mpr hC_pos, eventually_atTop.mpr ⟨K, fun k hk => ?_⟩⟩
  obtain ⟨G, color, hcard, hrain⟩ := hK k hk
  refine ⟨G, color, ?_, hrain⟩
  rw [one_div_mul_eq_div, div_le_iff₀ hC_pos]
  have hpow : ((2 ^ k : ℕ) : ℝ) ^ 2 = ((2 ^ (2 * k) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_mul, mul_comm k 2]
  rw [hpow]
  have hR : ((2 ^ (2 * k) : ℕ) : ℝ) ≤ (C : ℝ) * (G.edgeSet.ncard : ℝ) := by exact_mod_cast hcard
  linarith
