import OMAStatements.S_mo_376942
import Mathlib
open Matrix OMA.S_mo_376942
private lemma recL (y : ℕ → ℝ) (m k : ℕ) : minor y m (k+2) = minor y (m+1) (k+1) - y m * minor y (m+2) k := by
  let A := (T y).submatrix (fun i : Fin (k+2) => m+i.val) (fun i : Fin (k+2) => m+i.val)
  let B := A.submatrix (Fin.succAbove (Fin.succ (0 : Fin (k+1)))) Fin.succ
  have b : B.det = y m * minor y (m+2) k := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp (disch := omega) [B,A,Matrix.submatrix_apply,T,Fin.succAbove,minor, Matrix.submatrix_submatrix, Function.comp_def, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  change A.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, show (A.submatrix (Fin.succAbove (Fin.succ (0 : Fin (k+1)))) Fin.succ).det = _ from b]
  simp (disch := omega) [A,Matrix.submatrix_apply,T,minor,Matrix.submatrix_submatrix,Function.comp_def,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,sub_eq_add_neg]
private lemma splitL (y : ℕ → ℝ) (m k : ℕ) : minor y 1 (m+k+2) = minor y 1 (m+1) * minor y (m+2) (k+1) - minor y 1 m * y (m+1) * minor y (m+3) k := by
  induction m generalizing k with
  | zero => rw [Nat.zero_add]; simpa [minor, Matrix.det_unique, T] using recL y 1 k
  | succ m ih =>
    have e := ih 0
    have oneM (a : ℕ) : minor y a 1 = 1 := by simp [minor, Matrix.det_unique, T]
    simp [oneM, show ∀ a, minor y a 0 = 1 from fun _ => by simp [minor]] at e
    rw [show m+1+k+2 = m+(k+1)+2 by omega, ih, recL y (m+2) k, e]
    ring
theorem OMA.solution : type_of% @OMA.S_mo_376942.main := by
  intro y hy
  constructor
  · intro h
    have H (k m : ℕ) (hm : 1 ≤ m) : 0 < minor y m k := by
      induction k generalizing m with
      | zero => simp [minor]
      | succ k ih =>
        rcases m with _|m
        · omega
        rcases m with _|m
        · exact h _ (by omega)
        have a := splitL y m k
        have b := h (m+k+2) (by omega)
        have c : 0 < minor y 1 m := by cases m with | zero => simp [minor] | succ m => exact h _ (by omega)
        have d := mul_pos (mul_pos c (hy (m+1) (by omega))) (ih (m+3) (by omega))
        exact pos_of_mul_pos_right (by linarith : 0 < minor y 1 (m+1) * minor y (m+2) (k+1)) (h _ (by omega)).le
    exact fun m n hm _ => H _ _ hm
  · intro h n hn
    simpa [Nat.sub_add_cancel hn] using h 1 n (by decide) hn
