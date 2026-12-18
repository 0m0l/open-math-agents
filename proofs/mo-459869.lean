import OMAStatements.S_mo_459869
import Mathlib

/-!
With u+v > 0, u/(u+v) ≤ 1/4 means 4u ≤ u+v, i.e. u ≤ v/3. The integral of v/3 over [0,1]
is (1/2)/3 = 1/6, and 1/6 ≠ 1/4 numerically.
-/

theorem OMA.solution : type_of% @OMA.S_mo_459869.main := by
  refine ⟨fun u v _ _ huv => ?_, ?_, by norm_num⟩
  · rw [div_le_iff₀ huv]
    constructor <;> intro h <;> linarith
  · rw [intervalIntegral.integral_div, integral_id]
    norm_num
