import OMAStatements.S_oeis_a340063
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340063.main) := by
  rintro ⟨a, ⟨-, -, h1, -⟩, -, hr⟩
  have : (1:ℕ) ∈ Set.range a := ⟨1, h1⟩
  rw [hr] at this
  exact absurd this (by simp)

