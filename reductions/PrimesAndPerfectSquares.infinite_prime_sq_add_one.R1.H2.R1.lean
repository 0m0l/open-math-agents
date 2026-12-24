import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1

/-!
Sieve the values of the first quadratic on a dyadic interval at the fourth
root. On the surviving set a negative parity sign can come from a prime
or a product of three primes, counted with multiplicity. In the latter
case a prime divisor at most the cube root gives a congruence incidence.
Switching the order of summation separates this cost from the signed sum.
-/

namespace OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1_H2_R1

open Finset ArithmeticFunction

/-- An eventual upper bound on the total incidence count, summed by modulus. -/
def H1 : Prop :=
  let value (q : ℕ) := 100 * q ^ 2 + 1
  let rough (X : ℕ) := (Ico X (2 * X)).filter fun q => value q < (value q).minFac ^ 4
  let hit (p q : ℕ) := if p ^ 3 ≤ value q ∧ p ∣ value q then (1 : ℤ) else 0
  ∃ X₀ : ℕ, ∀ X ≥ X₀,
    5 * (∑ p ∈ (value (2 * X)).sqrt.primesLE, ∑ q ∈ rough X, hit p q) ≤
      2 * ((rough X).card : ℤ)

/-- A one-sided parity estimate along an unbounded sequence of intervals. -/
def H2 : Prop :=
  let value (q : ℕ) := 100 * q ^ 2 + 1
  let rough (X : ℕ) := (Ico X (2 * X)).filter fun q => value q < (value q).minFac ^ 4
  ∀ M : ℕ, ∃ X ≥ M, 5 * (∑ q ∈ rough X, liouville (value q)) < ((rough X).card : ℤ)

lemma sign_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

lemma composite_cost {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime)
    (hs : liouville n ≠ 1) : n.minFac ^ 3 ≤ n := by
  let p := n.minFac
  let m := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hm : 2 ≤ m := hp.two_le.trans (Nat.minFac_le_div (by omega) hc)
  have hmc : ¬ m.Prime := by
    intro h
    apply hs
    calc
      liouville n = liouville (p * m) := congrArg _ hpm.symm
      _ = 1 := by rw [liouville_apply_mul, sign_prime hp, sign_prime h]; norm_num
  have hleast : p ≤ m.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd m) (Nat.div_dvd_of_dvd (Nat.minFac_dvd n)))
  calc
    p ^ 3 = p * p ^ 2 := by ring
    _ ≤ p * m := Nat.mul_le_mul_left p
      ((Nat.pow_le_pow_left hleast 2).trans (Nat.minFac_sq_le_self (by omega) hmc))
    _ = n := hpm

lemma charge {n B : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) (hb : n ≤ B) :
    1 ≤ liouville n + 2 * (∑ p ∈ B.sqrt.primesLE,
      if p ^ 3 ≤ n ∧ p ∣ n then (1 : ℤ) else 0) := by
  let f (p : ℕ) : ℤ := if p ^ 3 ≤ n ∧ p ∣ n then 1 else 0
  have hf : ∀ p ∈ B.sqrt.primesLE, 0 ≤ f p := by
    intro p _
    unfold f
    split <;> decide
  change 1 ≤ liouville n + 2 * ∑ p ∈ B.sqrt.primesLE, f p
  by_cases hs : liouville n = 1
  · have := sum_nonneg hf
    omega
  have hmem : n.minFac ∈ B.sqrt.primesLE := Nat.mem_primesLE.mpr
    ⟨Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hc).trans hb),
      Nat.minFac_prime (by omega)⟩
  have cost := single_le_sum hf hmem
  have hitOne : f n.minFac = 1 := if_pos ⟨composite_cost hn hc hs, Nat.minFac_dvd n⟩
  have hsign : |liouville n| = 1 := by
    rw [liouville_apply (by omega), abs_pow]
    simp
  have := neg_le_abs (liouville n)
  omega

theorem main : H1 → H2 → OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H2 := by
  let value (q : ℕ) := 100 * q ^ 2 + 1
  let rough (X : ℕ) := (Ico X (2 * X)).filter fun q => value q < (value q).minFac ^ 4
  let hit (p q : ℕ) := if p ^ 3 ≤ value q ∧ p ∣ value q then (1 : ℤ) else 0
  rintro ⟨X₀, hdiv⟩ hpar M
  obtain ⟨X, hX, hsum⟩ := hpar (max 1 (max M X₀))
  change 5 * (∑ q ∈ rough X, liouville (value q)) < ((rough X).card : ℤ) at hsum
  have hcount : 5 * (∑ p ∈ (value (2 * X)).sqrt.primesLE, ∑ q ∈ rough X, hit p q) ≤
      2 * ((rough X).card : ℤ) := hdiv X (by omega)
  rw [sum_comm] at hcount
  by_contra h
  have point : ∀ q ∈ rough X, (1 : ℤ) ≤ liouville (value q) +
      2 * ∑ p ∈ (value (2 * X)).sqrt.primesLE, hit p q := by
    intro q hq
    obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_filter.mp hq).1
    have hn : 2 ≤ value q := by
      have hq1 : 1 ≤ q := by omega
      unfold value
      have := Nat.pow_le_pow_left hq1 2
      omega
    have hc : ¬ (value q).Prime := fun hp => h ⟨q, by omega, Or.inl hp⟩
    apply charge hn hc
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hu.le 2)) 1
  have total := sum_le_sum point
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at total
  omega

end OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1_H2_R1
