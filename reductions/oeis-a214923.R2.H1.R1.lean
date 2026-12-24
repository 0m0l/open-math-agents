import OMAReductions.R_oeis_a214923_R2
import Mathlib

/-!
  Threshold split for H1 of oeis-a214923.R2 at cutoff = 0.
  For cutoff ≤ 0, count = 0 satisfies cutoff ≤ 0 and (0 : ℤ) ≤ 240 * 0.
  The leftover is every cutoff > 0.
-/

namespace OMA.R_oeis_a214923_R2_H1_R1

open Finset OMA.S_oeis_a214923

def H1 : Prop :=
  ∀ cutoff : ℕ, cutoff ≤ 0 → ∃ count : ℕ, cutoff ≤ count ∧ (count : ℤ) ≤ 240 * ∑ index ∈ range count,
    if 18 ≤ index then balance (Nat.fib index / 64) - balance (Nat.fib index / 2 ^ (Nat.log 2 (Nat.fib index) - 5)) else 0

def H2 : Prop :=
  ∀ cutoff : ℕ, 0 < cutoff → ∃ count : ℕ, cutoff ≤ count ∧ (count : ℤ) ≤ 240 * ∑ index ∈ range count,
    if 18 ≤ index then balance (Nat.fib index / 64) - balance (Nat.fib index / 2 ^ (Nat.log 2 (Nat.fib index) - 5)) else 0

theorem H1_holds : H1 := by
  intro cutoff hc
  refine ⟨0, hc, ?_⟩
  simp

theorem main : H1 → H2 → OMA.R_oeis_a214923_R2.H1 := by
  intro h1 h2 cutoff
  rcases Nat.lt_or_ge 0 cutoff with h | h
  · exact h2 cutoff h
  · exact h1 cutoff h

end OMA.R_oeis_a214923_R2_H1_R1
