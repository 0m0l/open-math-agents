import OMAReductions.R_oeis_a214923_R2
import Mathlib

/-!
  Threshold split for H2 of oeis-a214923.R2 at cutoff = 18.
  For every cutoff ≤ 18, count = 18 has every index ∈ range 18 strictly less than 18,
  so every summand is 0 and 300 * 0 ≤ 18. The leftover is every cutoff > 18.
-/

namespace OMA.R_oeis_a214923_R2_H2_R1

open Finset OMA.S_oeis_a214923

def H1 : Prop :=
  ∀ cutoff : ℕ, cutoff ≤ 18 → ∃ count : ℕ, cutoff ≤ count ∧ 300 * (∑ index ∈ range count,
    if 18 ≤ index then balance (Nat.fib index / 64) - balance (Nat.fib index / 2 ^ (Nat.log 2 (Nat.fib index) - 5)) else 0) ≤ (count : ℤ)

def H2 : Prop :=
  ∀ cutoff : ℕ, 18 < cutoff → ∃ count : ℕ, cutoff ≤ count ∧ 300 * (∑ index ∈ range count,
    if 18 ≤ index then balance (Nat.fib index / 64) - balance (Nat.fib index / 2 ^ (Nat.log 2 (Nat.fib index) - 5)) else 0) ≤ (count : ℤ)

theorem H1_holds : H1 := by
  intro cutoff hc
  refine ⟨18, hc, ?_⟩
  have hzero : (∑ index ∈ range 18,
      if 18 ≤ index then balance (Nat.fib index / 64) - balance (Nat.fib index / 2 ^ (Nat.log 2 (Nat.fib index) - 5)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]
  rw [hzero]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a214923_R2.H2 := by
  intro h1 h2 cutoff
  rcases Nat.lt_or_ge 18 cutoff with h | h
  · exact h2 cutoff h
  · exact h1 cutoff h

end OMA.R_oeis_a214923_R2_H2_R1
