import OMAStatements.S_mo_440213
import Mathlib.Tactic.NormNum

open OMA.S_mo_440213

theorem OMA.solution : type_of% @OMA.S_mo_440213.main := by
  constructor
  · intro L M _ _
    unfold P
    rw [inv_inv, inv_inv, mul_comm]
  · rintro ⟨c, a, b, h⟩
    specialize h (-1 / 2) 1 (by norm_num) one_ne_zero
    norm_num [Q] at h
