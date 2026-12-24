import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R3

theorem OMA.solution : OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3.H1 := by
  intro n hn hcop
  by_contra hp
  have h1 : 2 * n + 1 ≠ 1 := by omega
  have hmin := Nat.minFac_prime h1
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < 2 * n + 1) hp
  have hle : (2 * n + 1).minFac ≤ n := by
    by_contra h
    push Not at h
    have : (n + 1) * (n + 1) ≤ (2 * n + 1).minFac ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul h h
    nlinarith
  have hd1 : (2 * n + 1).minFac ∣ n.factorial :=
    Nat.dvd_factorial hmin.pos hle
  have hd2 : (2 * n + 1).minFac ∣ (2 * n + 1) ^ 2 :=
    Dvd.dvd.pow (Nat.minFac_dvd _) two_ne_zero
  have hg := Nat.dvd_gcd hd1 hd2
  rw [hcop] at hg
  exact hmin.not_dvd_one hg
