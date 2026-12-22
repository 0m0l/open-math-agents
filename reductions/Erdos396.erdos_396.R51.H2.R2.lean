import OMAReductions.R_Erdos396_erdos_396_R51
import Mathlib

/-! Reduce the private descending carry problem to aligned witnesses that
avoid large prime factors and pass the governor tests in the remaining range. -/

namespace OMA.R_Erdos396_erdos_396_R51_H2_R2

open Finset

/-- Above twice the shift range a divisor of a window term has the same
valuation demand and carry supply as in that term's governor test. -/
def H1 : Prop :=
  ∀ k n i p : ℕ, k < n → i ≤ k → p.Prime → 2 * k < p → (p ∣ n - i) →
    ((n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p ↔
      (n - i).factorization p ≤ (n - i).centralBinom.factorization p)

/-- Above the square-root threshold the window can only pass by avoiding the prime. -/
def H2 : Prop :=
  ∀ k n p : ℕ, k < n → p.Prime → 2 * k < p → n + n < p ^ 2 →
    ((n.descFactorial (k + 1)).factorization p ≤
      ((Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)).card ↔
      ¬ p ∣ n.descFactorial (k + 1))

/-- The two smallest widths have witnesses in the prescribed progression. -/
def H3 : Prop :=
  ∀ k : ℕ, k ≤ 1 → ∃ n : ℕ, k < n ∧
    (∏ p ∈ (k + 1).factorial.primeFactors, p ^ ((k + 1).factorial.factorization p + 1)) ∣ n + 1 ∧
    n.descFactorial (k + 1) ∣ n.centralBinom

/-- At each larger width find a single aligned window passing all three tests. -/
def H4 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ n : ℕ, k < n ∧
    (∏ p ∈ (k + 1).factorial.primeFactors, p ^ ((k + 1).factorial.factorization p + 1)) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k →
      (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → n + n < p ^ 2 →
      ¬ p ∣ n.descFactorial (k + 1)) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → p ^ 2 ≤ n + n →
      ∀ i ≤ k, (p ∣ n - i) → (n - i).factorization p ≤ (n - i).centralBinom.factorization p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R51.H2 := by
  intro hshift hcut hsmall hwitness k
  have hcarry (n p : ℕ) (hp : p.Prime) :
      n.centralBinom.factorization p =
        ((Ico 1 (Nat.log p (n + n) + 1)).filter
          (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
  by_cases hk : k ≤ 1
  · obtain ⟨n, hkn, hM, hd⟩ := hsmall k hk
    refine ⟨n, hkn, hM, fun p hp _ => ?_⟩
    rw [← hcarry n p hp]
    exact ((Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr
      (Nat.succ_le_of_lt hkn)).ne' (Nat.centralBinom_pos n).ne').mpr hd) p
  · obtain ⟨n, hkn, hM, hband, habove, hbelow⟩ := hwitness k (by omega)
    refine ⟨n, hkn, hM, fun p hp hwidth => ?_⟩
    by_cases hpk : p ≤ 2 * k
    · rw [← hcarry n p hp]
      exact hband p hp hwidth hpk
    have hkp : 2 * k < p := Nat.lt_of_not_ge hpk
    by_cases hab : n + n < p ^ 2
    · exact (hcut k n p hkn hp hkp hab).mpr (habove p hp hkp hab)
    rw [← hcarry n p hp]
    by_cases hd : p ∣ n.descFactorial (k + 1)
    · rw [Nat.descFactorial_eq_prod_range] at hd
      obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
      have hik : i ≤ k := by have := mem_range.mp hi; omega
      exact (hshift k n i p hkn hik hp hkp hpi).mpr
        (hbelow p hp hkp (Nat.le_of_not_gt hab) i hik hpi)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R51_H2_R2
