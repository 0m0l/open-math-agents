import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1

-- Retains the prime-factor exchange argument shortened by @ppleskov.
-- The gcd-totient product formula handles the factors of 42 together.
open Nat in
theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R1.H3 := by
  have K (k) (a : 42 ∣ k) (b : ¬ 43 ∣ k) : φ (42 * k) = φ (43 * k) := by
    have h := totient_gcd_mul_totient_mul 42 k
    norm_num [Nat.gcd_eq_left a, show φ 42 = 12 by decide] at h
    rw [totient_mul_of_prime_of_not_dvd (by norm_num) b]
    omega
  intro n _ _ h
  by_cases c : 43 ∣ n
  · obtain ⟨j, rfl⟩ := c
    exact ⟨42 * j, by omega, K j (by omega) (by omega)⟩
  · obtain ⟨k, rfl⟩ : 42 ∣ n := by omega
    exact ⟨43 * k, by omega, (K k (by omega) (by omega)).symm⟩
