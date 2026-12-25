import OMAStatements.S_mo_496406
import Mathlib

namespace OMA_H_S
open OMA.S_mo_496406

lemma pow_hyp (l : ℝ) (n : ℕ) : (hypDiag l) ^ n = hypDiag ((n : ℝ) * l) := by
  have h : ∀ x : ℝ, hypDiag x = Matrix.diagonal ![Real.exp (x / 2), Real.exp (-(x / 2))] := by
    intro x
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hypDiag]
  rw [h, h, Matrix.diagonal_pow]
  congr 1
  funext i
  fin_cases i
  · simp [← Real.exp_nat_mul]; ring_nf
  · simp [← Real.exp_nat_mul]; ring_nf

lemma tr_hyp (l : ℝ) : (hypDiag l).trace = 2 * Real.cosh (l / 2) := by
  simp [hypDiag, Matrix.trace_fin_two, Real.cosh_eq]; ring

lemma ch : 2 * Real.cosh (Real.log ((3 + Real.sqrt 5) / 2)) = 3 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hp : (0:ℝ) < (3 + Real.sqrt 5) / 2 := by positivity
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hp]
  field_simp
  nlinarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_496406.main := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlp : 0 < Real.log ((3 + Real.sqrt 5) / 2) := Real.log_pos (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l n hl
    refine ⟨?_, OMA_H_S.tr_hyp l, ?_, ?_, OMA_H_S.pow_hyp l n, ?_⟩
    · simp [OMA.S_mo_496406.hypDiag, Matrix.det_fin_two, ← Real.exp_add]
    · rw [OMA_H_S.tr_hyp]
      have : 1 < Real.cosh (l / 2) := Real.one_lt_cosh.2 (by positivity)
      linarith
    · rw [integral_one_div_of_pos one_pos (Real.exp_pos l), div_one, Real.log_exp]
    · rw [OMA_H_S.pow_hyp, OMA_H_S.tr_hyp]
  · intro A _ h
    omega
  · intro l hl h
    have h1 : Real.cosh (Real.log ((3 + Real.sqrt 5) / 2)) ≤ Real.cosh (l / 2) := by
      have := OMA_H_S.ch
      linarith
    rw [Real.cosh_le_cosh, abs_of_pos hlp, abs_of_nonneg (by linarith : 0 ≤ l / 2)] at h1
    linarith
  · refine ⟨by linarith, OMA_H_S.ch, ?_, ?_⟩
    · simp [OMA.S_mo_496406.arnoldCat, Matrix.det_fin_two]
    · simp [OMA.S_mo_496406.arnoldCat, Matrix.trace_fin_two]
  · intro h L δ hh hd
    have e : Real.exp (h * (L + δ)) - Real.exp (h * L) = Real.exp (h * L) * (Real.exp (h * δ) - 1) := by
      rw [mul_add, Real.exp_add]; ring
    have hx : 0 ≤ h * δ := by positivity
    have hE := Real.exp_pos (h * L)
    refine ⟨e, ?_, ?_⟩
    · rw [e]
      have := Real.add_one_le_exp (h * δ)
      nlinarith
    · intro h1
      rw [e]
      have := Real.abs_exp_sub_one_le (x := h * δ) (by rw [abs_of_nonneg hx]; exact h1)
      rw [abs_of_nonneg hx] at this
      have := (le_abs_self _).trans this
      nlinarith
