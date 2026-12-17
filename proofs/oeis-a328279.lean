import OMAStatements.S_oeis_a328279
import Mathlib.Tactic

open OMA.S_oeis_a328279

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328279.main) := by
  rintro ⟨series, recurrence⟩
  have c := series 18
  have s := recurrence 18 (by decide)
  norm_num [lag, numerator, List.getD] at c s
  omega
