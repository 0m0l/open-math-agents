import OMAStatements.S_oeis_a382091
import Mathlib

/-! The conjecture says the sequence is a permutation of the positive integers. The reduction
separates the numbers by the role they play in the rule: a prime congruent to 3 modulo 4 may
only be taken while fewer such primes than primes congruent to 1 modulo 4 have occurred, every
other number is only subject to the common factor rule. H1 collects everything except these
primes, H2 is the statement that each of these primes eventually gets its turn. -/

namespace OMA.R_oeis_a382091_R1
open OMA.S_oeis_a382091

/-- The sequence takes positive values, takes no value twice, and every positive integer that is
not a prime congruent to `3` modulo `4` occurs in it. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → 1 ≤ a n) ∧ Set.InjOn a {n : ℕ | 1 ≤ n} ∧
    ∀ m : ℕ, 1 ≤ m → ¬ (m.Prime ∧ m % 4 = 3) → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Every prime congruent to `3` modulo `4` occurs in the sequence. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 → ∃ n : ℕ, 1 ≤ n ∧ a n = p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a382091.main := by
  intro h1 h2
  obtain ⟨hpos, hinj, hsur⟩ := h1
  refine ⟨fun n hn => hpos n hn, hinj, ?_⟩
  intro m hm
  by_cases hc : m.Prime ∧ m % 4 = 3
  · obtain ⟨n, hn, hnm⟩ := h2 m hc.1 hc.2
    exact ⟨n, hn, hnm⟩
  · obtain ⟨n, hn, hnm⟩ := hsur m hm hc
    exact ⟨n, hn, hnm⟩

end OMA.R_oeis_a382091_R1
