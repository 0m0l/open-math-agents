import OMAStatements.S_mo_354390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α _ hα n
  set b : ℤ := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋
  have hrel : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    have : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n =
        α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
    rw [this, hα, mul_zero]
  have hf3_le := Int.floor_le (α ^ (n + 3))
  have hf3_lt := Int.lt_floor_add_one (α ^ (n + 3))
  have hf2_le := Int.floor_le (α ^ (n + 2))
  have hf2_lt := Int.lt_floor_add_one (α ^ (n + 2))
  have hf1_le := Int.floor_le (α ^ (n + 1))
  have hf1_lt := Int.lt_floor_add_one (α ^ (n + 1))
  have hf0_le := Int.floor_le (α ^ n)
  have hf0_lt := Int.lt_floor_add_one (α ^ n)
  have hb_gt : (-2 : ℝ) < (b : ℝ) := by
    dsimp [b]; push_cast; linarith
  have hb_lt : (b : ℝ) < (3 : ℝ) := by
    dsimp [b]; push_cast; linarith
  have hb_ge : (-2 : ℤ) ≤ b := le_of_lt (by exact_mod_cast hb_gt)
  have hb_le : b ≤ (3 : ℤ) := le_of_lt (by exact_mod_cast hb_lt)
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hb_ge, hb_le⟩) (sub_self b)
