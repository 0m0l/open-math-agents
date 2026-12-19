import OMAStatements.S_oeis_a294646
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a294646.main) := by
  intro h
  apply (h 9814447404 (by omega)).2.2
  rw [show 2 * 9814447404 - 2 = 19628894806 from rfl,
    show 2 * 9814447404 + 1 = 19628894809 from rfl, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  reduce_mod_char
