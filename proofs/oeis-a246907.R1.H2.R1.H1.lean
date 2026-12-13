import OMAReductions.R_oeis_a246907_R1_H2_R1

-- Step oeis-a246907.R1.H2.R1.H1
-- Credit: @Cameron-Lyons

open ArithmeticFunction OMA.R_oeis_a246907_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a246907_R1_H2_R1.H1 := by
  intro n hn hne hse
  have hsig : n + 1 ≤ sigma 1 n := succ_le_sigma hn
  have hNeven : Even (n + sigma 1 n) := hne.add hse
  obtain ⟨c, hc⟩ := hNeven
  have h2c : n + sigma 1 n = 2 * c := by omega
  have hc2 : 2 ≤ c := by omega
  have hbd : 3 * c + 1 ≤ sigma 1 (2 * c) := three_mul_succ_le_sigma hc2
  rw [← h2c] at hbd
  omega
