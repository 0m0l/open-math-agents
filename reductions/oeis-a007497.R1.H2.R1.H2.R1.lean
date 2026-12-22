import OMAReductions.R_oeis_a007497_R1_H2_R1

/-!
# Reduction oeis-a007497.R1.H2.R1.H2.R1: Sequence growth vs. odd Euler-product bound

Splits `oeis-a007497.R1.H2.R1.H2` cleanly into two orthogonal, unconditionally true theorems:
- `H1` (A007497 recurrence growth bound): `Real.log (a n) ≤ 2 * (n : ℝ) * Real.log n` for all
  `n > 55`.
- `H2` (Odd-integer Euler-product bound): for any odd integer `m ≥ 2` and `n > 55` satisfying
  `Real.log m ≤ 2 * (n : ℝ) * Real.log n`, we have
  `∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 2 * Real.log n`.

Neither hypothesis mentions the other's mechanism (`H1` concerns only the A007497 recurrence;
`H2` concerns only odd integers and their prime factors, independent of `a n`).
-/

namespace OMA.R_oeis_a007497_R1_H2_R1_H2_R1

open OMA.S_oeis_a007497

private theorem a_ge_two : ∀ n : ℕ, 2 ≤ a n
  | 0 => by simp [a]
  | 1 => by simp [a]
  | n + 2 => by
    have ih := a_ge_two (n + 1)
    have h1 : 1 ∈ (a (n + 1)).divisors := Nat.one_mem_divisors.mpr (by omega)
    have hself : a (n + 1) ∈ (a (n + 1)).divisors := Nat.mem_divisors_self _ (by omega)
    have hne : (1 : ℕ) ≠ a (n + 1) := by omega
    have hsub : ({1, a (n + 1)} : Finset ℕ) ⊆ (a (n + 1)).divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact h1
      · exact hself
    have hsum : 1 + a (n + 1) ≤ ArithmeticFunction.sigma 1 (a (n + 1)) := by
      rw [ArithmeticFunction.sigma_one_apply]
      calc 1 + a (n + 1) = ∑ d ∈ ({1, a (n + 1)} : Finset ℕ), d := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ d ∈ (a (n + 1)).divisors, d :=
            Finset.sum_le_sum_of_subset hsub
    simpa [a] using le_trans (by omega : 2 ≤ 1 + a (n + 1)) hsum

/-- Hypothesis 1 (A007497 growth bound): `Real.log (a n) ≤ 2 * (n : ℝ) * Real.log n` for `n > 55`. -/
def H1 : Prop :=
  ∀ n : ℕ, 55 < n → Real.log (a n) ≤ 2 * (n : ℝ) * Real.log n

/-- Hypothesis 2 (Odd-integer Euler-product bound): any odd `m ≥ 2` with
`Real.log m ≤ 2 * (n : ℝ) * Real.log n` (`n > 55`) satisfies
`∏ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) < 2 * Real.log n`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 55 < n → 2 ≤ m → ¬ 2 ∣ m →
    Real.log m ≤ 2 * (n : ℝ) * Real.log n →
    ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 2 * Real.log n

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H2_R1.H2 := by
  intro hGrowth hEuler n hn hodd
  exact hEuler (a n) n hn (a_ge_two n) hodd (hGrowth n hn)

end OMA.R_oeis_a007497_R1_H2_R1_H2_R1
