import OMAStatements.S_mo_440213
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_440213

theorem OMA.solution : type_of% @OMA.S_mo_440213.main := by
  constructor
  · intro L M _ _
    simp only [P, inv_inv, mul_comm]
  · rintro ⟨c, a, b, h⟩
    have h1 := h 1 1 one_ne_zero one_ne_zero
    simp only [Q, inv_one, one_zpow, mul_one] at h1
    have hc : c = 1 := by linarith
    have h2 := h (-2) 1 (by norm_num) one_ne_zero
    rw [hc] at h2
    simp only [Q, inv_one, one_zpow, one_mul, mul_one] at h2
    have hL : (-2 : ℝ)⁻¹ + (-2 : ℝ)⁻¹ + 1 ^ 2 = 0 := by norm_num
    have hR : (-2 : ℝ) + (-2 : ℝ) + 1 ^ 2 = -3 := by norm_num
    rw [hL, hR] at h2
    have hz : (-2 : ℝ) ^ a ≠ 0 := zpow_ne_zero a (by norm_num)
    have : (-2 : ℝ) ^ a = 0 := by linarith
    exact hz this
