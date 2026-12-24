import OMAStatements.S_mo_270518
import Mathlib
open OMA.S_mo_270518 Matrix
theorem OMA.solution : type_of% @OMA.S_mo_270518.main := by
  refine ⟨fun i j => ?_, fun A B C => ?_, fun w hw => ⟨?_, by simp [path, Real.exp_neg, Real.exp_log hw], fun t => ?_, fun t => by simp [path, Real.exp_neg], fun _ => Real.log w • K, by simp [K], fun t i j => ?_, fun t i j => ?_⟩, fun g h V W _ hh => by simp [rightMetric, Matrix.mul_inv_rev, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (hh ▸ isUnit_one : IsUnit h.det)]⟩
  · fin_cases i <;> fin_cases j <;> norm_num [metric, basis, K, trace_fin_two, mul_apply]
  · simp [metric, connection, bracket, trace_fin_two, mul_apply]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [path, one_apply]
  · rw [K, ← diagonal_smul, exp_diagonal, Pi.exp_def, path]; congr; ext i; fin_cases i <;> simp [← Real.exp_eq_exp_ℝ]
  · have h := (hasDerivAt_id t).mul_const (Real.log w)
    fin_cases i <;> fin_cases j <;> simp [path, K, mul_apply, diagonal_apply] <;> first | simpa [mul_comm] using h.exp | simpa [mul_comm] using h.neg.exp | exact hasDerivAt_const _ _
  · simpa [connection, bracket, K] using hasDerivAt_const t ((Real.log w • K) i j)
