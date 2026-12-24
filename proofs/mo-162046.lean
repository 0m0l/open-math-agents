import OMAStatements.S_mo_162046
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_162046

theorem OMA.solution : type_of% @OMA.S_mo_162046.main := by
  intro x y hx hy
  have e {t : ℝ} (h : 0 < t) : t ^ (4 / 3 - 1 - 1 : ℝ) * (t ^ (4 / 3 - 1 : ℝ)) ^ 2 = 1 := by
    rw [sq, ← Real.rpow_add h, ← Real.rpow_add h]; norm_num
  simp [ux, uy, uxx, uyy, uxy, aronsson, Real.deriv_rpow_const]
  linear_combination 64 / 81 * e hx - 64 / 81 * e hy
