import OMAStatements.S_mo_152194
import Mathlib

/-!
(1) `|k a| = |k| |a|` and `|k| ≥ 1` for a nonzero integer `k`. (2) Take `k = 1`.
(3) `|a| / 2 / |a| = |a| / |a| / 2 = 1 / 2` since `|a| ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_152194.main := by
  intro a ha
  refine ⟨fun k hk => ?_, ⟨1, one_ne_zero, by simp⟩, ?_⟩
  · rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg a) (by exact_mod_cast Int.one_le_abs hk)
  · rw [div_right_comm, div_self (abs_ne_zero.mpr ha)]
