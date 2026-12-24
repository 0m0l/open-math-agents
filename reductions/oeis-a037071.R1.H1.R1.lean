import OMAReductions.R_oeis_a037071_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a037071.R1 at n = 1.
  For n = 0, 1, the least primes with n base-10 digits equal to 9 are 2, 19,
  matching (k, c) = (0, 2) and (1, 1) respectively.
  The leftover is every n > 1.
-/

namespace OMA.R_oeis_a037071_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1 → ∃ k c q : ℕ, k ≤ n ∧ c ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) ∧
    q + (9 - c) * 10 ^ k = (10 ^ (n + 1) / 9) * 9 ∧
    OMA.S_oeis_a037071.IsLeastPrimeWithDigits 9 n q

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k c q : ℕ, k ≤ n ∧ c ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) ∧
    q + (9 - c) * 10 ^ k = (10 ^ (n + 1) / 9) * 9 ∧
    OMA.S_oeis_a037071.IsLeastPrimeWithDigits 9 n q

theorem H1_holds : H1 := by
  intro n hn
  interval_cases n
  · refine ⟨0, 2, 2, by norm_num, by decide, by norm_num, by norm_num, by decide, ?_⟩
    intro q hq hqp
    have := hqp.two_le; omega
  · refine ⟨1, 1, 19, by norm_num, by decide, by norm_num, by norm_num, by decide, ?_⟩
    intro q hq hqp
    interval_cases q <;> first | (exfalso; exact absurd hqp (by decide)) | decide

theorem main : H1 → H2 → OMA.R_oeis_a037071_R1.H1 := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 1 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a037071_R1_H1_R1
