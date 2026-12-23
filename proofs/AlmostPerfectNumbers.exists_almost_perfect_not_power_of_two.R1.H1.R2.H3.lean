import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2

namespace AlmostPerfectR1H1R2H3Proof

private theorem target_proof :
    ∀ a m : ℕ, 1 ≤ a → Odd m → 1 < m →
      1 + (2 ^ (a + 1) - 1) * ArithmeticFunction.sigma 1 m = 2 * (2 ^ a * m) →
        ∀ s : ℕ, m = s ^ 2 → 2 ^ (a + 1) < s := by
  intro a m ha hm_odd hm1 heq s rfl
  have h2pow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ, mul_comm]
  have hpow_ge4 : 4 ≤ 2 ^ (a + 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs_odd : Odd s := by
    rcases Nat.even_or_odd s with ⟨k, rfl⟩ | h
    · exfalso
      have hev : Even ((k + k) ^ 2) := ⟨2 * k ^ 2, by ring⟩
      exact (Nat.not_odd_iff_even.mpr hev) hm_odd
    · exact h
  have hs1 : 1 < s := by
    by_contra hle
    have : s ≤ 1 := by omega
    interval_cases s <;> norm_num at hm1
  have hs_nprime : ¬ s.Prime := by
    intro hsp
    have hsig_p2 : ArithmeticFunction.sigma 1 (s ^ 2) = 1 + s + s ^ 2 := by
      rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hsp]
      simp [Finset.sum_range_succ]
    rw [hsig_p2] at heq
    have h1 : 1 ≤ 2 ^ (a + 1) := by omega
    have hZ : (1 : ℤ) + ((2 ^ (a + 1) : ℤ) - 1) * (1 + (s : ℤ) + (s : ℤ) ^ 2) =
        2 * ((2 ^ a : ℤ) * (s : ℤ) ^ 2) := by
      have := congrArg (Nat.cast (R := ℤ)) heq
      push_cast [Nat.cast_sub h1] at this
      exact this
    have h2powZ : (2 ^ (a + 1) : ℤ) = 2 * (2 ^ a : ℤ) := by push_cast [pow_succ]; ring
    have hfac : ((2 ^ (a + 1) : ℤ) - (s : ℤ)) * ((s : ℤ) + 1) = 0 := by nlinarith
    have hs_eq : (s : ℤ) = (2 ^ (a + 1) : ℤ) := by
      have hpos : (s : ℤ) + 1 ≠ 0 := by omega
      have h0 := (mul_eq_zero.mp hfac).resolve_right hpos
      linarith
    have hs_nat : s = 2 ^ (a + 1) := by exact_mod_cast hs_eq
    have hs_even : Even s := by rw [hs_nat, h2pow]; exact ⟨2 ^ a, by ring⟩
    exact (Nat.not_odd_iff_even.mpr hs_even) hs_odd
  -- Since s > 1 is composite, pick a proper divisor d with 1 < d < s
  obtain ⟨d, hd_dvd, hd_ne1, hd_lt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hs_nprime
  have hd_gt1 : 1 < d := by
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    omega
  have hs_lt_sq : s < s ^ 2 := by nlinarith
  have hd_dvd_sq : d ∣ s ^ 2 := hd_dvd.trans (dvd_pow_self s (by decide))
  have hsub : ({1, d, s, s ^ 2} : Finset ℕ) ⊆ (s ^ 2).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hd_dvd_sq, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_pow_self x (by decide), by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hsig_gt : 1 + s + s ^ 2 < ArithmeticFunction.sigma 1 (s ^ 2) := by
    rw [ArithmeticFunction.sigma_apply]
    have hsum4 : ∑ x ∈ ({1, d, s, s ^ 2} : Finset ℕ), x ^ 1 = 1 + d + s + s ^ 2 := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      ring
    have hle : ∑ x ∈ ({1, d, s, s ^ 2} : Finset ℕ), x ^ 1 ≤ ∑ x ∈ (s ^ 2).divisors, x ^ 1 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [hsum4] at hle
    omega
  have h1 : 1 ≤ 2 ^ (a + 1) := by omega
  have hZ : (1 : ℤ) + ((2 ^ (a + 1) : ℤ) - 1) * (ArithmeticFunction.sigma 1 (s ^ 2) : ℤ) =
      2 * ((2 ^ a : ℤ) * (s : ℤ) ^ 2) := by
    have := congrArg (Nat.cast (R := ℤ)) heq
    push_cast [Nat.cast_sub h1] at this
    exact this
  have h2powZ : (2 ^ (a + 1) : ℤ) = 2 * (2 ^ a : ℤ) := by push_cast [pow_succ]; ring
  have hsigZ : (1 : ℤ) + (s : ℤ) + (s : ℤ) ^ 2 < (ArithmeticFunction.sigma 1 (s ^ 2) : ℤ) := by
    exact_mod_cast hsig_gt
  have hmulZ : (1 : ℤ) + ((2 ^ (a + 1) : ℤ) - 1) * (1 + (s : ℤ) + (s : ℤ) ^ 2) <
      2 * ((2 ^ a : ℤ) * (s : ℤ) ^ 2) := by
    nlinarith
  have hltZ : ((2 ^ (a + 1) : ℤ) - (s : ℤ)) * ((s : ℤ) + 1) < 0 := by nlinarith
  have : (2 ^ (a + 1) : ℤ) < (s : ℤ) := by nlinarith
  exact_mod_cast this

end AlmostPerfectR1H1R2H3Proof

theorem OMA.solution :
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2.H3 :=
  AlmostPerfectR1H1R2H3Proof.target_proof
