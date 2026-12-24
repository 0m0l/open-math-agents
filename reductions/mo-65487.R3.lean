import OMAStatements.S_mo_65487

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_65487_R3

/-- The geometric sum for a power of an odd prime is strictly below three halves
of that power. We allow exponent zero so that the same bound covers the unit. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 3 ≤ p →
    2 * ArithmeticFunction.sigma 1 (p ^ k) < 3 * p ^ k

/-- The parity question for solutions whose odd argument is not a power of a
prime, with exponent zero included among prime-power representations. -/
def H2 : Prop :=
  ∀ z : ℕ, 0 < z → ArithmeticFunction.sigma 1 (2 * z - 1) = 3 * z →
    (¬ ∃ p k : ℕ, p.Prime ∧ 2 * z - 1 = p ^ k) → Even z

theorem prime_power_bound : H1 := by
  intro p k hp hp3
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ p k]
    have hmul : 3 * p ^ k ≤ p ^ k * p := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (p ^ k) hp3
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_65487.main := by
  intro h1 h2 z hz heq
  by_cases hpp : ∃ p k : ℕ, p.Prime ∧ 2 * z - 1 = p ^ k
  · obtain ⟨p, k, hp, hpow⟩ := hpp
    have hlt : 2 * ArithmeticFunction.sigma 1 (2 * z - 1) < 3 * (2 * z - 1) := by
      rw [hpow]
      by_cases hp3 : 3 ≤ p
      · exact h1 p k hp hp3
      · have hp2 : p = 2 := by
          have := hp.two_le
          omega
        cases k with
        | zero => simpa using h1 3 0 (by decide) (by decide)
        | succ k =>
          subst p
          rw [pow_succ] at hpow
          omega
    omega
  · exact h2 z hz heq hpp

end OMA.R_mo_65487_R3
