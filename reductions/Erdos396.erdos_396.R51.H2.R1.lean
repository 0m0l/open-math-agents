import OMAReductions.R_Erdos396_erdos_396_R51

/-!
# A squarefree window and a single large digit

Above the width, a prime can divide at most one term of the window.
Sieve out square divisors there. For each remaining prime divisor it
suffices to find one digit in the upper half of the base-p alphabet.
-/

namespace OMA.R_Erdos396_erdos_396_R51_H2_R1

open Finset

/-- Local squarefreeness passes to the product since distinct terms
are less than p apart. -/
def H1 : Prop :=
  ∀ n w p : ℕ, w ≤ n → p.Prime → w < p →
    (∀ i : ℕ, i < w → ¬ p ^ 2 ∣ n - i) →
    (n.descFactorial w).factorization p ≤ 1

/-- Find an aligned window avoiding large prime squares. At each large
prime dividing a term, exclude the digit strings confined to the lower
half of the alphabet above the units place. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∏ p ∈ (k + 1).factorial.primeFactors, p ^ ((k + 1).factorial.factorization p + 1)) ∣ n + 1 ∧
    ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → k + 1 < p → p ∣ n - i →
      (¬ p ^ 2 ∣ n - i) ∧ ∃ j : ℕ, 0 < j ∧ p < 2 * (n / p ^ j % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R51.H2 := by
  intro hlocal hfind k
  obtain ⟨n, hn, ha, hw⟩ := hfind k
  refine ⟨n, hn, ha, ?_⟩
  intro p hp hpk
  by_cases hd : p ∣ n.descFactorial (k + 1)
  · have hbound := hlocal n (k + 1) p hn hp hpk (by
      intro i hi hs
      exact (hw i (by omega) p hp hpk
        (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hs)).1 hs)
    rw [Nat.descFactorial_eq_prod_range] at hd
    obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨j, _, hj⟩ := (hw i (by simpa only [mem_range, Nat.lt_succ_iff] using hi) p hp hpk hpi).2
    have hc : p ^ (j + 1) ≤ n % p ^ (j + 1) + n % p ^ (j + 1) := by
      rw [pow_succ]
      rw [← Nat.mod_mul_right_div_self] at hj
      have hm := Nat.mul_le_mul_left (p ^ j) hj.le
      have hb := Nat.mul_div_le (n % (p ^ j * p)) (p ^ j)
      rw [mul_left_comm, two_mul] at hm
      omega
    have hl := Nat.le_log_of_pow_le hp.one_lt
      (hc.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _)))
    exact hbound.trans (Finset.card_pos.mpr
      ⟨j + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hc⟩⟩)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R51_H2_R1
