import OMAStatements.S_mo_432649
import Mathlib

/-!
Let Pr be the indicator of the primes and λ the Liouville function. For m ≥ 1,
(λ * Pr)(m) = ∑_{p ∣ m} λ(m/p) = -ω(m) λ(m), since λ(m) = λ(p) λ(m/p) = -λ(m/p).
Summing over m ≤ n and using ∑_{m ≤ n} (λ * Pr)(m) = ∑_{v ≤ n} λ(v) π(n/v) gives
∑_{v ≤ n} (π(n/v) + ω(v)) λ(v) = 0; the term v = 1 is π(n), which gives the formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432649.main := by
  intro n
  let Pr : ArithmeticFunction ℤ :=
    { toFun := fun v => if v.Prime then 1 else 0, map_zero' := if_neg Nat.not_prime_zero }
  have hpi : ∀ k, ∑ m ∈ Finset.Ioc 0 k, Pr m = (Nat.primeCounting k : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hc : Nat.primeCounting (k + 1) = Nat.primeCounting k + if (k + 1).Prime then 1 else 0 :=
        Nat.count_succ _ _
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le k), ih, hc]
      by_cases h : (k + 1).Prime <;> simp [Pr, h]
  have hconv : ∀ m, 0 < m → (ArithmeticFunction.liouville * Pr) m =
      -((m.primeFactors.card : ℤ) * (-1) ^ ArithmeticFunction.cardFactors m) := by
    intro m hm
    have hterm : ∀ i ∈ m.divisors, ArithmeticFunction.liouville (m / i) * Pr i =
        if i.Prime then -((-1 : ℤ) ^ ArithmeticFunction.cardFactors m) else 0 := by
      intro i hi
      rw [Nat.mem_divisors] at hi
      by_cases hp : i.Prime
      · have hPi : Pr i = 1 := by simp [Pr, hp]
        have hl : ArithmeticFunction.liouville m =
            ArithmeticFunction.liouville i * ArithmeticFunction.liouville (m / i) := by
          rw [← ArithmeticFunction.liouville_apply_mul, Nat.mul_div_cancel' hi.1]
        rw [if_pos hp, hPi, ← ArithmeticFunction.liouville_apply hm.ne', hl,
          ArithmeticFunction.liouville_apply hp.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hp]
        ring
      · have hPi : Pr i = 0 := by simp [Pr, hp]
        rw [if_neg hp, hPi, mul_zero]
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun a b => ArithmeticFunction.liouville a * Pr b),
      Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      ← Nat.primeFactors_eq_to_filter_divisors_prime, Finset.sum_const, nsmul_eq_mul]
    ring
  have key := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum ArithmeticFunction.liouville Pr n
  have e1 : ∀ m ∈ Finset.Ioc 0 n, (ArithmeticFunction.liouville * Pr) m =
      -((m.primeFactors.card : ℤ) * (-1) ^ ArithmeticFunction.cardFactors m) :=
    fun m hm => hconv m (Finset.mem_Ioc.1 hm).1
  have e2 : ∀ v ∈ Finset.Ioc 0 n,
      ArithmeticFunction.liouville v * ∑ m ∈ Finset.Ioc 0 (n / v), Pr m =
        (Nat.primeCounting (n / v) : ℤ) * (-1) ^ ArithmeticFunction.cardFactors v := by
    intro v hv
    rw [hpi, ArithmeticFunction.liouville_apply (Finset.mem_Ioc.1 hv).1.ne', mul_comm]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at key
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.Icc_eq_empty (by norm_num)]
    simp
  have h01 : Finset.Ioc 0 1 = {1} := by
    ext v
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  have hI : Finset.Icc 2 n = Finset.Ioc 1 n := by
    ext v
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le 1) hn,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le 1) hn, h01, Finset.sum_singleton,
    Finset.sum_singleton, Nat.primeFactors_one, Finset.card_empty, Nat.cast_zero,
    ArithmeticFunction.cardFactors_one, Nat.div_one, Finset.sum_neg_distrib] at key
  rw [hI, Finset.sum_congr rfl (fun v _ => add_mul _ _ _), Finset.sum_add_distrib]
  linear_combination -key
