import OMAStatements.S_oeis_a188766
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a188766.main := by
  intro n
  unfold OMA.S_oeis_a188766.InSeq OMA.S_oeis_a188766.IsComposite
  generalize OMA.S_oeis_a188766.goldbachCount n = c
  constructor
  · rintro ⟨h1, h | ⟨h2, h3⟩⟩
    · subst h
      exact ⟨h1, by omega, Nat.not_prime_one⟩
    · exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    by_cases hc : 1 < c
    · exact Or.inr ⟨hc, h3⟩
    · left
      omega
