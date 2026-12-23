import OMAStatements.S_mo_404849

/-! Prime-power reduction for MO 404849. Credit: @bigdegenenergy. -/

namespace OMA.R_mo_404849_R1

/-- In the prime-power case there is no odd perfect number of this form. -/
def H1 : Prop :=
  ∀ q k n : ℕ, Nat.Prime q → q % 4 = 1 → k % 4 = 1 → 0 < n →
    Nat.Coprime q n → Odd (q ^ k * n ^ 2) → IsPrimePow n →
    ¬ Nat.Perfect (q ^ k * n ^ 2)

/-- The remaining divisibility question, with at least two distinct primes in `n`. -/
def H2 : Prop :=
  ∀ q k n : ℕ, Nat.Prime q → q % 4 = 1 → k % 4 = 1 → 0 < n →
    Nat.Coprime q n → Odd (q ^ k * n ^ 2) → Nat.Perfect (q ^ k * n ^ 2) →
    n.primeFactors.Nontrivial → n ∣ ArithmeticFunction.sigma 1 (n ^ 2)

private lemma sigma_prime_pow_bound {p b : ℕ} (hp : Nat.Prime p) (hb : b + 1 ≤ p)
    (a : ℕ) : b * ArithmeticFunction.sigma 1 (p ^ a) < (b + 1) * p ^ a := by
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have hb' : (b + 1) * p ^ a ≤ p ^ (a + 1) := by
      rw [pow_succ, mul_comm (p ^ a) p]
      exact Nat.mul_le_mul_right _ hb
    have h := Nat.add_lt_add_right ih (b * p ^ (a + 1))
    rw [Nat.add_mul, one_mul]
    omega

/-- The two prime-power factors have abundancy ratios below `5/4` and `3/2`. -/
theorem prime_power_case : H1 := by
  intro q k n hq hq4 _hnk hn hc ho hpp hperf
  obtain ⟨p, a, hp, ha, hpa⟩ := (isPrimePow_nat_iff n).mp hpp
  have hpn : p ∣ n := hpa ▸ dvd_pow_self p (Nat.ne_of_gt ha)
  have hpd : p ∣ q ^ k * n ^ 2 :=
    dvd_trans (dvd_trans hpn (dvd_pow_self n (by decide : 2 ≠ 0))) (dvd_mul_left _ _)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have := ho.ne_two_of_dvd_nat hpd
    omega
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    omega
  have hpos : 0 < q ^ k * n ^ 2 := by
    exact Nat.mul_pos (pow_pos hq.pos _) (pow_pos hn _)
  have hs : ArithmeticFunction.sigma 1 (q ^ k * n ^ 2) = 2 * (q ^ k * n ^ 2) := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hcp : Nat.Coprime (q ^ k) (n ^ 2) := (hc.pow_left k).pow_right 2
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcp] at hs
  have hqbound := sigma_prime_pow_bound (b := 4) hq hq5 k
  have hpbound : 2 * ArithmeticFunction.sigma 1 (n ^ 2) < 3 * n ^ 2 := by
    rw [← hpa, ← pow_mul]
    exact sigma_prime_pow_bound (b := 2) hp hp3 (a * 2)
  have hbound : 8 * (ArithmeticFunction.sigma 1 (q ^ k) *
      ArithmeticFunction.sigma 1 (n ^ 2)) < 15 * (q ^ k * n ^ 2) := by
    calc
      _ = (4 * ArithmeticFunction.sigma 1 (q ^ k)) *
          (2 * ArithmeticFunction.sigma 1 (n ^ 2)) := by ring
      _ ≤ (5 * q ^ k) * (2 * ArithmeticFunction.sigma 1 (n ^ 2)) :=
        Nat.mul_le_mul_right _ hqbound.le
      _ < (5 * q ^ k) * (3 * n ^ 2) :=
        Nat.mul_lt_mul_of_pos_left hpbound (by positivity)
      _ = _ := by ring
  rw [hs] at hbound
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_404849.main := by
  intro h1 h2 q k n hq hq4 hk4 hn hcop hodd hperf
  by_cases hone : n = 1
  · rw [hone]
    exact one_dvd _
  by_cases hpow : IsPrimePow n
  · exact (h1 q k n hq hq4 hk4 hn hcop hodd hpow hperf).elim
  · have htwo : 2 ≤ n := by omega
    exact h2 q k n hq hq4 hk4 hn hcop hodd hperf
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le htwo).mp hpow)

end OMA.R_mo_404849_R1
