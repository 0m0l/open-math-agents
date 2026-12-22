import OMAStatements.S_oeis_a366908
import Mathlib

/-! The conjecture says the sequence is a permutation of the positive integers. The reduction
separates the prime powers from the other numbers: H1 says the sequence is positive and injective
and contains every prime power, H2 says it contains every other positive integer. -/

namespace OMA.R_oeis_a366908_R1
open OMA.S_oeis_a366908

/-- The sequence takes positive values, takes no value twice, and every prime power occurs
in it. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → 1 ≤ a n) ∧ Set.InjOn a {n : ℕ | 1 ≤ n} ∧
    ∀ p e : ℕ, p.Prime → 1 ≤ e → ∃ n : ℕ, 1 ≤ n ∧ a n = p ^ e

/-- Every positive integer that is not a prime power occurs in the sequence. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ¬ IsPrimePow m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366908.main := by
  intro h1 h2
  obtain ⟨hpos, hinj, hpp⟩ := h1
  refine ⟨fun n hn => hpos n hn, hinj, ?_⟩
  intro m hm
  by_cases hc : IsPrimePow m
  · obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff m).mp hc
    obtain ⟨n, hn, hnm⟩ := hpp p e hp he
    exact ⟨n, hn, hnm⟩
  · obtain ⟨n, hn, hnm⟩ := h2 m hm hc
    exact ⟨n, hn, hnm⟩

end OMA.R_oeis_a366908_R1
