import OMAReductions.R_Erdos647_erdos_647_variants_lim_R1

open Filter ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_lim_R1.H1 := by
  intro h
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := h M
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, hmn, hle⟩ := hN n hn
  refine le_ciSup_of_le (Finite.bddAbove_range _) ⟨m, hmn⟩ ?_
  have hσ : (σ 0 m : ℕ) = m.divisors.card := by
    simp [ArithmeticFunction.sigma_apply]
  dsimp
  omega
