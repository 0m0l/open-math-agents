import OMAStatements.S_mo_452599
import Mathlib.Data.Complex.BigOperators

open OMA.S_mo_452599
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_452599.main := by
  intro n U V
  constructor
  · rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
      Matrix.trace_mul_cycle, ← Matrix.UnitaryGroup.mul_val, inv_mul_cancel,
      Matrix.UnitaryGroup.one_val, one_mul]
  constructor
  · change Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℂ)) = _
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  let A : Matrix (Fin n) (Fin n) ℂ := U
  have diagonal_bound (i : Fin n) : ‖A i i‖ ≤ 1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i)
      (Matrix.UnitaryGroup.star_mul_self U)
    change (star A * A) i i = (1 : Matrix (Fin n) (Fin n) ℂ) i i at h
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [Matrix.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at h
    have hsum : (∑ j : Fin n, Complex.normSq (A j i)) = 1 := by
      simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h
    apply (sq_le_one_iff₀ (norm_nonneg _)).mp
    rw [Complex.sq_norm, ← hsum]
    exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (A j i)) (Finset.mem_univ i)
  change ‖∑ i : Fin n, A i i‖ ≤ (n : ℝ)
  calc
    ‖∑ i : Fin n, A i i‖ ≤ ∑ i : Fin n, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => diagonal_bound i
    _ = (n : ℝ) := by simp
