import OMAStatements.S_oeis_a358209
import Mathlib

/-! The conjecture says the sequence is a permutation of the positive integers. The reduction
separates the even numbers from the odd ones: H1 says the sequence is positive and injective and
contains every even number, H2 says it contains every odd number. -/

namespace OMA.R_oeis_a358209_R1
open OMA.S_oeis_a358209

/-- The sequence takes positive values, takes no value twice, and every even positive integer
occurs in it. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → 1 ≤ a n) ∧ Set.InjOn a {n : ℕ | 1 ≤ n} ∧
    ∀ m : ℕ, 1 ≤ m → Even m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Every odd positive integer occurs in the sequence. -/
def H2 : Prop := ∀ m : ℕ, Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358209.main := by
  intro h1 h2
  obtain ⟨hpos, hinj, hev⟩ := h1
  refine ⟨fun n hn => hpos n hn, hinj, ?_⟩
  intro m hm
  rcases Nat.even_or_odd m with h | h
  · obtain ⟨n, hn, hnm⟩ := hev m hm h
    exact ⟨n, hn, hnm⟩
  · obtain ⟨n, hn, hnm⟩ := h2 m h
    exact ⟨n, hn, hnm⟩

end OMA.R_oeis_a358209_R1
