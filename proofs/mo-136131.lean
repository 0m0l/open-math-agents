import OMAStatements.S_mo_136131
import Mathlib

open MvPolynomial OMA.S_mo_136131

theorem OMA.solution : type_of% @OMA.S_mo_136131.main := by
  intro q hq
  refine ⟨X 0 ^ 2 - X 0, X 0, ?_, by simp, fun x v hx hd => ?_, fun _ => 0, fun _ => 1, by simp, by simp, by simp⟩
  · rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt] <;> simp [totalDegree_X_pow]
  simp [differential, Fin.sum_univ_three, Pi.single_apply] at hx hd ⊢
  exact hd.resolve_left fun h => (one_ne_zero : (1 : ZMod q) ≠ 0) (by linear_combination (2 * x 0 - 1) * h - 4 * hx)
