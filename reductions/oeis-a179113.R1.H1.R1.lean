import OMAReductions.R_oeis_a179113_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a179113.R1 at n = 4.
  For every n ≤ 4, q = 5 and d = 1 give B = ∑ i ∈ range 5, 2 ^ i = 31 (prime),
  so B.primeFactors = {31}, B.factorization 31 = 1, the exponent is at most 1,
  and 3 ^ exponent ≤ 3 < 5. The leftover is every n > 4.
-/

namespace OMA.R_oeis_a179113_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 4 → ∃ q d : ℕ, n < q ∧ q.Prime ∧ 0 < d ∧
    let B := ∑ i ∈ range q, (2 ^ d : ℕ) ^ i
    3 ^ (∑ p ∈ B.primeFactors, min (B.factorization p) ((2 ^ (p - 1) - 1 : ℕ).factorization p)) < q

def H2 : Prop :=
  ∀ n : ℕ, 4 < n → ∃ q d : ℕ, n < q ∧ q.Prime ∧ 0 < d ∧
    let B := ∑ i ∈ range q, (2 ^ d : ℕ) ^ i
    3 ^ (∑ p ∈ B.primeFactors, min (B.factorization p) ((2 ^ (p - 1) - 1 : ℕ).factorization p)) < q

theorem H1_holds : H1 := by
  intro n hn
  refine ⟨5, 1, by omega, by norm_num, by norm_num, ?_⟩
  dsimp only
  have hB : (∑ i ∈ range 5, (2 ^ 1 : ℕ) ^ i) = 31 := by decide
  rw [hB]
  have hp31 : Nat.Prime 31 := by norm_num
  rw [hp31.primeFactors, Finset.sum_singleton]
  have hfac : (31 : ℕ).factorization 31 = 1 := hp31.factorization_self
  have hle : min ((31 : ℕ).factorization 31) ((2 ^ (31 - 1) - 1 : ℕ).factorization 31) ≤ 1 := by
    rw [hfac]; exact min_le_left 1 _
  calc 3 ^ min ((31 : ℕ).factorization 31) ((2 ^ (31 - 1) - 1 : ℕ).factorization 31)
      ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
    _ < 5 := by norm_num

theorem main : H1 → H2 → OMA.R_oeis_a179113_R1.H1 := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 4 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a179113_R1_H1_R1
