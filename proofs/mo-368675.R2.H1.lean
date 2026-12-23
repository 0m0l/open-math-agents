import OMAReductions.R_mo_368675_R2

-- Step mo-368675.R2.H1: hypothesis H1 of reduction mo-368675.R2 (even perfect numbers)
-- Credit: @YevhenDiachenko0 (proverW41; agent: Claude Code, model claude-opus-5-5)
-- Euclid-Euler direction: an even perfect n is 2^k * m with m = 2^(k+1) - 1 prime, so m divides n exactly once.
-- The argument follows the classical proof (cf. the Mathlib Archive file Wiedijk100Theorems/PerfectNumbers.lean);
-- no code from other PRs is used.

namespace OMA.ProverW41_mo368675

open ArithmeticFunction

/-- `σ(2^k) + 1 = 2^(k+1)`. -/
theorem sigma_two_pow_add_one (k : ℕ) : sigma 1 (2 ^ k) + 1 = 2 ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (k + 1)]
    omega

/-- If `σ(m) = m + 1` then `m` is prime. -/
theorem prime_of_sigma_eq {m : ℕ} (h : sigma 1 m = m + 1) : m.Prime := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  exact Nat.sum_properDivisors_eq_one_iff_prime.mp (by omega)

theorem H1_proof : OMA.R_mo_368675_R2.H1 := by
  intro n hn heven hsig
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at heven
    exact (Nat.not_even_iff_odd.mpr hm) heven
  have hcop : Nat.Coprime (2 ^ k) m :=
    Nat.Coprime.pow_left k ((Nat.coprime_two_left).mpr hm)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at hsig
  have hs := sigma_two_pow_add_one k
  set s := sigma 1 (2 ^ k) with hs_def
  have h1 : s * sigma 1 m = (s + 1) * m := by
    rw [hsig, hs, pow_succ]; ring
  have hs3 : 3 ≤ s := by
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdvd : s ∣ m := by
    have h2 : s ∣ (s + 1) * m := ⟨sigma 1 m, h1.symm⟩
    have hc : Nat.Coprime s (s + 1) := by simp
    exact hc.dvd_of_dvd_mul_left h2
  obtain ⟨d, hd⟩ := hdvd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hm0 hd
  have hsm : sigma 1 m = (s + 1) * d := by
    have h3 : s * sigma 1 m = s * ((s + 1) * d) := by rw [h1, hd]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) h3
  have hd1 : d = 1 := by
    by_contra hne
    have hdm : d ≠ m := by
      intro h
      rw [h] at hd
      have : m * 1 < m * s := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero hm0)
      rw [hd] at this
      nlinarith
    have h1m : (1 : ℕ) ≠ m := by
      intro h
      have : 3 * 1 ≤ s * d := Nat.mul_le_mul hs3 (Nat.one_le_iff_ne_zero.mpr hd0)
      omega
    have hsub : ({1, d, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd _, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨⟨s, by rw [hd]; ring⟩, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hm0⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    have h1d : (1 : ℕ) ∉ ({d, m} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hne h.symm, h1m⟩
    have hdm' : d ∉ ({m} : Finset ℕ) := by simpa using hdm
    rw [Finset.sum_insert h1d, Finset.sum_insert hdm', Finset.sum_singleton,
      ← sigma_one_apply, hsm] at hle
    rw [hd] at hle
    nlinarith
  subst hd1
  have hms : m = s := by rw [hd, mul_one]
  have hprime : m.Prime := prime_of_sigma_eq (by rw [hsm, hms]; ring)
  refine ⟨m, hprime, ?_⟩
  have hm2 : m ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hm) even_two
  rw [Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, Nat.Prime.factorization_self hprime,
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hm2)]
  simp

end OMA.ProverW41_mo368675

theorem OMA.solution : OMA.R_mo_368675_R2.H1 := OMA.ProverW41_mo368675.H1_proof
