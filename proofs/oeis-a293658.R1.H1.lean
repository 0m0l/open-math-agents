import OMAReductions.R_oeis_a293658_R1
import Mathlib

open OMA.S_oeis_a293658 OMA.R_oeis_a293658_R1

theorem OMA.solution : OMA.R_oeis_a293658_R1.H1 := by
  refine ⟨?_, by dsimp only [HasEqualDigits]; decide⟩
  intro k
  have hdig : Nat.digits 5 3121 = [1, 4, 4, 4, 4] := by decide
  rw [← List.rotate_mod, hdig]
  have hmod : k % 5 < 5 := Nat.mod_lt k (by norm_num)
  interval_cases (k % 5) <;> norm_num [Nat.ofDigits]
