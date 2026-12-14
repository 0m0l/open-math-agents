import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1

open Nat

theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R1.H1 := by
  have e {k} (h : ¬ 2 ∣ k) : φ (2 * k) = φ k := by
    simp [totient_mul_of_prime_of_not_dvd prime_two h]
  have o {k} (h : ¬ 3 ∣ k) : φ (3 * k) = 2 * φ k := by
    simp [totient_mul_of_prime_of_not_dvd prime_three h, totient_prime prime_three]
  have d {k} (h : 2 ∣ k) : φ (2 * k) = 2 * φ k := totient_mul_of_prime_of_dvd prime_two h
  intro n hn _
  by_cases h2 : 2 ∣ n
  · by_cases h4 : 4 ∣ n
    · by_cases h3 : 3 ∣ n
      · obtain ⟨j, rfl⟩ := h3
        exact ⟨2 * j, by omega, by rw [d (by omega), o (by omega)]⟩
      · obtain ⟨k, rfl⟩ := h2
        exact ⟨3 * k, by omega, by rw [d (by omega), o (by omega)]⟩
    · obtain ⟨k, rfl⟩ := h2
      exact ⟨k, by omega, (e (by omega)).symm⟩
  · exact ⟨2 * n, by omega, e h2⟩
