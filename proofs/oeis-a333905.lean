import OMAStatements.S_oeis_a333905
import Mathlib

open OMA.S_oeis_a333905

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a333905.main) :=
  fun ⟨a, b, _⟩ => absurd (a 8) (by simp [lag, numerator, b 1])
