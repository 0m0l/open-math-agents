import OMAStatements.S_mo_194272
import Mathlib

/-!
An integer of absolute value one is 1 or -1 (abs_eq). The volume of an interval [c, d] with
c = min, d = max is d - c, and max - min equals the absolute difference |b - (-a)| = |a + b|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  refine ⟨fun v hv => (abs_eq zero_le_one).mp hv, fun a b => ?_⟩
  rw [Real.volume_Icc, max_sub_min_eq_abs, sub_neg_eq_add, add_comm]
