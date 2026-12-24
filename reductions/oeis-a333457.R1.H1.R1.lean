import OMAReductions.R_oeis_a333457_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a333457.R1 at n = 6.
  For every n ≤ 6, r = 1 and b = 3 give at least 6 primes in [400, 1000] with
  base-10 digit sum 10: {433, 523, 541, 613, 631, 811}. The leftover is every n > 6.
-/

namespace OMA.R_oeis_a333457_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 6 → ∃ r b : ℕ,
    n ≤ ((Icc (100 * (b + 1)) (10 ^ b)).filter fun p => p.Prime ∧ (Nat.digits 10 p).sum = 10 ^ r).card

def H2 : Prop :=
  ∀ n : ℕ, 6 < n → ∃ r b : ℕ,
    n ≤ ((Icc (100 * (b + 1)) (10 ^ b)).filter fun p => p.Prime ∧ (Nat.digits 10 p).sum = 10 ^ r).card

theorem H1_holds : H1 := by
  intro n hn
  refine ⟨1, 3, ?_⟩
  let S : Finset ℕ := {433, 523, 541, 613, 631, 811}
  have hcard : S.card = 6 := by decide
  have hsub : S ⊆ (Icc (100 * (3 + 1)) (10 ^ 3)).filter
      (fun p => p.Prime ∧ (Nat.digits 10 p).sum = 10 ^ 1) := by
    intro p hp
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [mem_filter, mem_Icc]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by decide⟩)
  exact le_trans hn (hcard ▸ Finset.card_le_card hsub)

theorem main : H1 → H2 → OMA.R_oeis_a333457_R1.H1 := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 6 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a333457_R1_H1_R1
