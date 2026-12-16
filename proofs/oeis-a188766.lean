import OMAStatements.S_oeis_a188766
import Mathlib

open OMA.S_oeis_a188766 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188766.main := by
  intro n
  unfold InSeq IsComposite
  constructor
  · rintro ⟨h1, h | ⟨h2, h3⟩⟩
    · refine ⟨h1, by omega, ?_⟩
      rw [h]; exact Nat.not_prime_one
    · exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    by_cases h : goldbachCount n = 1
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h3⟩
