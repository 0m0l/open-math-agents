import OMAReductions.R_Erdos1204_erdos_1204_variants_A_upper_R1

-- Shorter proof (the first solve keeps its credit).
-- Chebyshev bound plus log k ≥ (log 4 + 1)/δ eventually.

open Filter Real

theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_variants_A_upper_R1.H2 := fun δ hδ => by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h.eventually (Chebyshev.eventually_primeCounting_le one_pos), h.eventually ((tendsto_log_atTop.eventually_ge_atTop ((log 4 + 1) / δ)).and (eventually_gt_atTop 1))] with k hk ⟨hl, h1⟩
  rw [Nat.floor_natCast, le_div_iff₀ (log_pos h1)] at hk
  rw [div_le_iff₀ hδ] at hl
  nlinarith [log_pos h1]
