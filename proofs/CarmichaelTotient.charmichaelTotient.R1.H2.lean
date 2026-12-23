import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1

-- Retains @JamesSlash's prime-factor exchange construction.
-- Uses @ppleskov's shared-key organization, also present in PR #18450.
-- The gcd-totient product formula handles the factors of 6 together.
open Nat in
theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R1.H2 := by
  have K (k) (a : 6 ∣ k) (b : ¬ 7 ∣ k) : φ (6 * k) = φ (7 * k) := by
    have h := totient_gcd_mul_totient_mul 6 k
    norm_num [Nat.gcd_eq_left a, show φ 6 = 2 by decide] at h
    rw [totient_mul_of_prime_of_not_dvd (by norm_num) b]
    omega
  intro n _ _
  by_cases c : 7 ∣ n
  · obtain ⟨j, rfl⟩ := c
    exact ⟨6 * j, by omega, K j (by omega) (by omega)⟩
  · obtain ⟨k, rfl⟩ : 6 ∣ n := by omega
    exact ⟨7 * k, by omega, (K k (by omega) (by omega)).symm⟩
