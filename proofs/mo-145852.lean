import OMAStatements.S_mo_145852
import Mathlib

/-!
Entrywise: (1/x - 1) + 1 = 1/x, whose inverse is x; and 0 ≤ 1/x - 1 means 1 ≤ 1/x,
which for x > 0 is x ≤ 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145852.main := by
  intro n x hx
  refine ⟨fun i => ?_, forall_congr' fun i => ?_⟩
  · rw [sub_add_cancel, one_div, inv_inv]
  · rw [sub_nonneg, one_le_div₀ (hx i)]
