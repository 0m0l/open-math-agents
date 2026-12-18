import OMAStatements.S_mse_1731766

open OMA.S_mse_1731766

-- The runner with speed two completes two laps each time the runner with speed one returns.
-- Robert Wilms notes the integer-time obstruction at https://math.stackexchange.com/a/3612145.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1731766.main) := by
  intro claim
  obtain ⟨n, _, hn⟩ := claim 2 (by decide) ![2, 1] (by decide) (by decide) (by decide) 0
  have hg : (Finset.univ.erase (0 : Fin 2)).gcd ![2, 1] = 1 := by decide
  have ht : returnTime ![2, 1] (0 : Fin 2) = 1 := by simp [returnTime, hg]
  rw [ht, mul_one] at hn
  change 1 / (2 : ℝ) ≤ distToStart (2 * (n : ℝ)) at hn
  have hcast : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by simp
  rw [hcast, distToStart, round_natCast] at hn
  norm_num at hn
