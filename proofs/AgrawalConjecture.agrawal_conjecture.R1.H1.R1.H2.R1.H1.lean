import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1

open Polynomial Finset

theorem OMA.solution :
    OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro hcore n p hn1 hnotp hodd hp hp5 hcop hmin hndvd
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_ge3 : 3 ≤ n.minFac := by
    have h2le : 2 ≤ n.minFac := hmf_prime.two_le
    by_contra hlt
    have hmf2 : n.minFac = 2 := by omega
    have h2dvd : 2 ∣ n := hmf2 ▸ Nat.minFac_dvd n
    obtain ⟨k, hk⟩ := hodd
    omega
  have hn21 : 21 ≤ n := by nlinarith
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have hne2 : ¬ 2 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega
    have hne3 : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
      omega
    omega
  have hmod_ne0 : n % p ≠ 0 := by
    intro h0
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h0
    have hgcd : Nat.gcd n p = p := Nat.gcd_eq_right hdvd
    rw [hcop.gcd_eq_one] at hgcd
    omega
  have hmod_ne1 : n % p ≠ 1 := by
    intro h1
    have hdvd : p ∣ n - 1 := by
      have := Nat.div_add_mod n p
      rw [h1] at this
      exact ⟨n / p, by omega⟩
    have hsq : n ^ 2 - 1 = (n - 1) * (n + 1) := by
      zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by nlinarith]
      ring
    exact hndvd (hsq ▸ dvd_mul_of_dvd_left hdvd (n + 1))
  have hmod_ne_pm1 : n % p ≠ p - 1 := by
    intro h1
    have hdvd : p ∣ n + 1 := by
      have := Nat.div_add_mod n p
      rw [h1] at this
      refine ⟨n / p + 1, ?_⟩
      rw [mul_add, mul_one]
      have hp1 : 1 ≤ p := hp.one_lt.le
      omega
    have hsq : n ^ 2 - 1 = (n - 1) * (n + 1) := by
      zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by nlinarith]
      ring
    exact hndvd (hsq ▸ dvd_mul_of_dvd_right hdvd (n - 1))
  have hmod_lt : n % p < p := Nat.mod_lt n hp.pos
  have h2le : 2 ≤ n % p := by omega
  have hle_p : n % p + 2 ≤ p := by omega
  obtain ⟨q, k, hq, hk1, hqkdvd, hndvd_poly⟩ :=
    hcore n p hn21 hnotp hodd hmf_ge3 hp hp6 h2le hle_p hmin
  refine ⟨q ^ k, ?_, hqkdvd, hndvd_poly⟩
  exact hq.isPrimePow.pow (by omega)
