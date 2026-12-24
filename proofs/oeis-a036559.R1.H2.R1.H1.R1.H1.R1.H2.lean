import OMAReductions.R_oeis_a036559_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a036559_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n p hn hn6 t e he heq
  set u : ℤ := |t|
  have hu : 0 ≤ u := abs_nonneg t
  have hu2 : u ^ 2 = t ^ 2 := sq_abs t
  have hprod : ((p : ℤ) - u) * ((p : ℤ) + u) = 24 * (n : ℤ) * e ^ 2 := by
    nlinarith [heq, hu2]
  have he2 : 1 ≤ e ^ 2 := by
    have : 0 < e ^ 2 := sq_pos_of_ne_zero he
    omega
  have hpos : 0 < ((p : ℤ) - u) * ((p : ℤ) + u) := by
    nlinarith [he2]
  have hpu_pos : 0 < (p : ℤ) + u := by
    by_contra h
    have : (p : ℤ) + u = 0 := by omega
    rw [this, mul_zero] at hpos
    omega
  have hmu_pos : 0 < (p : ℤ) - u := by
    nlinarith [hpos, hpu_pos]
  have heven_prod : (((p : ℤ) - u) * ((p : ℤ) + u)) % 2 = 0 := by
    rw [hprod]
    exact Int.emod_eq_zero_of_dvd ⟨12 * (n : ℤ) * e ^ 2, by ring⟩
  have hmu_even : 2 ∣ ((p : ℤ) - u) := by
    have hpar : ((p : ℤ) + u) % 2 = ((p : ℤ) - u) % 2 := by omega
    by_contra h
    have h1 : ((p : ℤ) - u) % 2 = 1 := by omega
    have h2 : ((p : ℤ) + u) % 2 = 1 := by omega
    have h3 : (((p : ℤ) - u) * ((p : ℤ) + u)) % 2 = 1 := by
      rw [Int.mul_emod, h1, h2]
      norm_num
    omega
  have hpu_even : 2 ∣ ((p : ℤ) + u) := by
    rcases hmu_even with ⟨k, hk⟩
    exact ⟨k + u, by linarith⟩
  have hn_odd : n % 2 = 1 := by
    rcases hn.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hn_prime_int : Prime (n : ℤ) := Nat.prime_iff_prime_int.mp hn
  have h2_prime_int : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hdvd : (n : ℤ) ∣ ((p : ℤ) - u) * ((p : ℤ) + u) := by
    rw [hprod]
    exact ⟨24 * e ^ 2, by ring⟩
  rcases hn_prime_int.dvd_or_dvd hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk_pos : 0 < k := by nlinarith
    have hk_even : 2 ∣ k := by
      rcases hmu_even with ⟨m, hm⟩
      have h2nk : (2 : ℤ) ∣ (n : ℤ) * k := ⟨m, by linarith⟩
      rcases h2_prime_int.dvd_or_dvd h2nk with h2n | h2k
      · omega
      · exact h2k
    have hk2 : 2 ≤ k := by
      rcases hk_even with ⟨b, hb⟩
      omega
    have : 2 * (n : ℤ) ≤ (p : ℤ) - u := by nlinarith
    omega
  · have hk_pos : 0 < k := by nlinarith
    have hk_even : 2 ∣ k := by
      rcases hpu_even with ⟨m, hm⟩
      have h2nk : (2 : ℤ) ∣ (n : ℤ) * k := ⟨m, by linarith⟩
      rcases h2_prime_int.dvd_or_dvd h2nk with h2n | h2k
      · omega
      · exact h2k
    rcases hk_even with ⟨b, hb⟩
    have hb_pos : 1 ≤ b := by omega
    by_cases hb1 : b = 1
    · have hpu_eq : (p : ℤ) + u = 2 * (n : ℤ) := by nlinarith
      have hmu_eq : (p : ℤ) - u = 12 * e ^ 2 := by
        have : ((p : ℤ) - u) * (2 * (n : ℤ)) = 24 * (n : ℤ) * e ^ 2 := by
          rw [← hpu_eq, hprod]
        nlinarith
      have : 12 ≤ (p : ℤ) - u := by nlinarith [he2]
      omega
    · have hb2 : 2 ≤ b := by omega
      have : 4 * (n : ℤ) ≤ (p : ℤ) + u := by nlinarith
      omega
