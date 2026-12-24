import OMAStatements.S_mo_127667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_127667.main := by
  intro a
  constructor
  · rintro ⟨⟨k, h1, h2⟩, ⟨l, h3, h4⟩⟩
    have : ∃ m : ℤ, a + 5*m = 1 ∨ a + 5*m = 2 := by
      refine ⟨k, ?_⟩
      omega
    exact this
  · rintro ⟨k, h | h⟩
    · exact ⟨⟨k, by omega, by omega⟩, ⟨k, by omega, by omega⟩⟩
    · exact ⟨⟨k, by omega, by omega⟩, ⟨k, by omega, by omega⟩⟩
