import OMAStatements.S_arxiv_1809_04186
import Mathlib

open OMA.S_arxiv_1809_04186
open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_04186.main := by
  intro n m k hnk V A
  have hA : A = !![2 * n, 2 * m - 1; 2 * m - 1, 2 * k] := by
    simp only [A, V, seifertMatrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hinv : A⁻¹ = -!![2 * k, 1 - 2 * m; 1 - 2 * m, 2 * n] := by
    apply Matrix.inv_eq_right_inv
    rw [hA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (4 : ℚ) * hnk | linear_combination (-4 : ℚ) * hnk
  refine ⟨hinv, ?_⟩
  intro x y v linking
  have hl : linking = 2 * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2) := by
    simp only [linking, v, hinv]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  refine ⟨hl, ?_⟩
  intro hn hk
  rw [hl]
  have key : k * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2) = (k * x - m * y) * (k * x - (m - 1) * y) := by
    linear_combination y ^ 2 * hnk
  constructor
  · intro h0
    have : (k * x - m * y) * (k * x - (m - 1) * y) = 0 := by
      rw [← key]
      have : k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2 = 0 := by linarith
      rw [this, mul_zero]
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · intro h
    have : (k * x - m * y) * (k * x - (m - 1) * y) = 0 := by
      rcases h with h | h <;> simp [h]
    rw [← key] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hk
    · rw [h, mul_zero]
