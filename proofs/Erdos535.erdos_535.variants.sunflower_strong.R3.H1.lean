import OMAReductions.R_Erdos535_erdos_535_variants_sunflower_strong_R3

theorem OMA.solution :
    OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R3.H1 := by
  intro hcore r hr
  obtain ⟨C, hC⟩ := hcore hr
  refine ⟨(C : ℝ) + 1, by positivity, fun k A h1 h2 => ?_⟩
  have hcard : (A.card : ℝ) ≤ (C : ℝ) ^ k := by exact_mod_cast hC k A h1 h2
  exact le_trans hcard (pow_le_pow_left₀ (Nat.cast_nonneg C) (by linarith) k)
