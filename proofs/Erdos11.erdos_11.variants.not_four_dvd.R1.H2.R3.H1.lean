import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3

-- Step Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R3.H1: hypothesis H1 of reduction Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R3
-- Credit: @survexman
-- H1 := ∀ n : ℕ, n % 4 = 2 → Squarefree (n - 1) → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l
-- Take k = n - 1 and l = 0: n % 4 = 2 gives n ≥ 1, so n = (n - 1) + 2 ^ 0.

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3.H1 := by
  intro n hn hsq
  refine ⟨n - 1, 0, hsq, ?_⟩
  rw [pow_zero]
  omega
