import OMAReductions.R_oeis_a380450_R1_H2_R1
open OMA.S_oeis_a380450

theorem OMA.solution : OMA.R_oeis_a380450_R1_H2_R1.H1 := by
  intro v hv
  subst hv
  refine ⟨1, le_refl 1, ?_⟩
  have hp : prime 1 = 2 := by simp [prime, Nat.nth_prime_zero_eq_two]
  unfold a
  rw [hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  simp only [Finset.mem_range] at hk
  interval_cases k
  · simpa [OMA.S_oeis_a380450.primorial] using Nat.not_prime_one
  · have : OMA.S_oeis_a380450.primorial 1 = 2 := by simp [OMA.S_oeis_a380450.primorial, Nat.nth_prime_zero_eq_two]
    rw [this]
    decide
