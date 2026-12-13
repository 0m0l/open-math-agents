import OMAStatements.S_oeis_a263326
import Mathlib

open OMA.S_oeis_a263326

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263326.main) := by
  intro h
  have a := (h 31 1 (by decide) (by decide)).1
  have d5 : Nat.divisors 5 = {1, 5} := by decide
  have d1 : Nat.divisors 1829 = {1, 31, 59, 1829} := by decide +kernel
  have e : shiftedDivisorSum 31 1 5 = shiftedDivisorSum 31 1 1829 := by
    unfold shiftedDivisorSum
    rw [d5, d1]
    norm_num
  have := a (by decide : 5 ∈ Set.Ioi 0) (by decide : 1829 ∈ Set.Ioi 0) (congr_arg Int.fract e)
  omega
