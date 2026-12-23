import OMAStatements.S_mo_307481
import Mathlib

-- Problem: mo-307481
-- Upstream: https://mathoverflow.net/questions/307481
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_307481
namespace OMA.Aux_mo_307481
variable {K : Type} [Field K] [NeZero (2 : K)]

omit [NeZero (2 : K)] in
lemma flipEntry (A : Skew6 K) (i j : Fin 6) : A.val j i = -A.val i j :=
  congrFun (congrFun (show A.val.transpose = -A.val from A.property) i) j

lemma diag (A : Skew6 K) (i : Fin 6) : A.val i i = 0 := by
  apply (mul_eq_zero.mp (show (2 : K) * A.val i i = 0 by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact flipEntry A i i)).resolve_left (NeZero.ne _)

omit [NeZero (2 : K)] in
lemma step40 (A : Skew6 K) (a b c d : Fin 6) :
    (-1) ^ (0 : ℕ) * (A.val.submatrix ![2, 3, 4, 5] ![a, b, c, d]) 0 (0 : Fin 4) * ((A.val.submatrix ![2, 3, 4, 5] ![a, b, c, d]).submatrix Fin.succ (0 : Fin 4).succAbove).det =
    (-1) ^ 0 * A.val 2 a * (A.val.submatrix ![3, 4, 5] ![b, c, d]).det := by
  rw [Matrix.submatrix_submatrix]
  refine congrArg (fun M => (-1) ^ (0 : ℕ) * A.val 2 a * Matrix.det M) ?_
  congr 1
omit [NeZero (2 : K)] in
lemma step41 (A : Skew6 K) (a b c d : Fin 6) :
    (-1) ^ (1 : ℕ) * (A.val.submatrix ![2, 3, 4, 5] ![a, b, c, d]) 0 (1 : Fin 4) * ((A.val.submatrix ![2, 3, 4, 5] ![a, b, c, d]).submatrix Fin.succ (1 : Fin 4).succAbove).det =
    (-1) ^ 1 * A.val 2 b * (A.val.submatrix ![3, 4, 5] ![a, c, d]).det := by
  rw [Matrix.submatrix_submatrix]
  refine congrArg (fun M => (-1) ^ (1 : ℕ) * A.val 2 b * Matrix.det M) ?_
  congr 1
  funext i
  fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma step42 (A : Skew6 K) (a b c d : Fin 6) :
    (-1) ^ (2 : ℕ) * (A.val.submatrix ![2, 3, 4, 5] ![a, b, c, d]) 0 (2 : Fin 4) * ((A.val.submatrix ![2, 3, 4, 5] ![a, b, c, d]).submatrix Fin.succ (2 : Fin 4).succAbove).det =
    (-1) ^ 2 * A.val 2 c * (A.val.submatrix ![3, 4, 5] ![a, b, d]).det := by
  rw [Matrix.submatrix_submatrix]
  refine congrArg (fun M => (-1) ^ (2 : ℕ) * A.val 2 c * Matrix.det M) ?_
  congr 1
  funext i
  fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma step43 (A : Skew6 K) (a b c d : Fin 6) :
    (-1) ^ (3 : ℕ) * (A.val.submatrix ![2, 3, 4, 5] ![a, b, c, d]) 0 (3 : Fin 4) * ((A.val.submatrix ![2, 3, 4, 5] ![a, b, c, d]).submatrix Fin.succ (3 : Fin 4).succAbove).det =
    (-1) ^ 3 * A.val 2 d * (A.val.submatrix ![3, 4, 5] ![a, b, c]).det := by
  rw [Matrix.submatrix_submatrix]
  refine congrArg (fun M => (-1) ^ (3 : ℕ) * A.val 2 d * Matrix.det M) ?_
  congr 1
  funext i
  fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma expand4 (A : Skew6 K) (a b c d : Fin 6) : (A.val.submatrix ![2, 3, 4, 5] ![a, b, c, d]).det =
    (-1) ^ 0 * A.val 2 a * (A.val.submatrix ![3, 4, 5] ![b, c, d]).det + ((-1) ^ 1 * A.val 2 b * (A.val.submatrix ![3, 4, 5] ![a, c, d]).det + ((-1) ^ 2 * A.val 2 c * (A.val.submatrix ![3, 4, 5] ![a, b, d]).det + ((-1) ^ 3 * A.val 2 d * (A.val.submatrix ![3, 4, 5] ![a, b, c]).det))) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  exact (congrArg₂ (· + ·) (step40 A a b c d) (congrArg₂ (· + ·) (step41 A a b c d) (congrArg₂ (· + ·) (step42 A a b c d) (step43 A a b c d))))
omit [NeZero (2 : K)] in
lemma minorabcd (A : Skew6 K) (a b c d : Fin 6) :
    (A.val.submatrix ![2, 3, 4, 5] ![a, b, c, d]).det =
    (A.val 2 a * (A.val 3 b * (A.val 4 c * A.val 5 d - A.val 4 d * A.val 5 c) - A.val 3 c * (A.val 4 b * A.val 5 d - A.val 4 d * A.val 5 b) + A.val 3 d * (A.val 4 b * A.val 5 c - A.val 4 c * A.val 5 b)) - A.val 2 b * (A.val 3 a * (A.val 4 c * A.val 5 d - A.val 4 d * A.val 5 c) - A.val 3 c * (A.val 4 a * A.val 5 d - A.val 4 d * A.val 5 a) + A.val 3 d * (A.val 4 a * A.val 5 c - A.val 4 c * A.val 5 a)) + A.val 2 c * (A.val 3 a * (A.val 4 b * A.val 5 d - A.val 4 d * A.val 5 b) - A.val 3 b * (A.val 4 a * A.val 5 d - A.val 4 d * A.val 5 a) + A.val 3 d * (A.val 4 a * A.val 5 b - A.val 4 b * A.val 5 a)) - A.val 2 d * (A.val 3 a * (A.val 4 b * A.val 5 c - A.val 4 c * A.val 5 b) - A.val 3 b * (A.val 4 a * A.val 5 c - A.val 4 c * A.val 5 a) + A.val 3 c * (A.val 4 a * A.val 5 b - A.val 4 b * A.val 5 a))) := by
  rw [expand4]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring
omit [NeZero (2 : K)] in
lemma step50 (A : Skew6 K) (a b c d e : Fin 6) :
    (-1) ^ (0 : ℕ) * (A.val.submatrix ![1, 2, 3, 4, 5] ![a, b, c, d, e]) 0 (0 : Fin 5) * ((A.val.submatrix ![1, 2, 3, 4, 5] ![a, b, c, d, e]).submatrix Fin.succ (0 : Fin 5).succAbove).det =
    (-1) ^ 0 * A.val 1 a * (A.val.submatrix ![2, 3, 4, 5] ![b, c, d, e]).det := by
  rw [Matrix.submatrix_submatrix]
  refine congrArg (fun M => (-1) ^ (0 : ℕ) * A.val 1 a * Matrix.det M) ?_
  congr 1
omit [NeZero (2 : K)] in
lemma step51 (A : Skew6 K) (a b c d e : Fin 6) :
    (-1) ^ (1 : ℕ) * (A.val.submatrix ![1, 2, 3, 4, 5] ![a, b, c, d, e]) 0 (1 : Fin 5) * ((A.val.submatrix ![1, 2, 3, 4, 5] ![a, b, c, d, e]).submatrix Fin.succ (1 : Fin 5).succAbove).det =
    (-1) ^ 1 * A.val 1 b * (A.val.submatrix ![2, 3, 4, 5] ![a, c, d, e]).det := by
  rw [Matrix.submatrix_submatrix]
  refine congrArg (fun M => (-1) ^ (1 : ℕ) * A.val 1 b * Matrix.det M) ?_
  congr 1
  funext i
  fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma step52 (A : Skew6 K) (a b c d e : Fin 6) :
    (-1) ^ (2 : ℕ) * (A.val.submatrix ![1, 2, 3, 4, 5] ![a, b, c, d, e]) 0 (2 : Fin 5) * ((A.val.submatrix ![1, 2, 3, 4, 5] ![a, b, c, d, e]).submatrix Fin.succ (2 : Fin 5).succAbove).det =
    (-1) ^ 2 * A.val 1 c * (A.val.submatrix ![2, 3, 4, 5] ![a, b, d, e]).det := by
  rw [Matrix.submatrix_submatrix]
  refine congrArg (fun M => (-1) ^ (2 : ℕ) * A.val 1 c * Matrix.det M) ?_
  congr 1
  funext i
  fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma step53 (A : Skew6 K) (a b c d e : Fin 6) :
    (-1) ^ (3 : ℕ) * (A.val.submatrix ![1, 2, 3, 4, 5] ![a, b, c, d, e]) 0 (3 : Fin 5) * ((A.val.submatrix ![1, 2, 3, 4, 5] ![a, b, c, d, e]).submatrix Fin.succ (3 : Fin 5).succAbove).det =
    (-1) ^ 3 * A.val 1 d * (A.val.submatrix ![2, 3, 4, 5] ![a, b, c, e]).det := by
  rw [Matrix.submatrix_submatrix]
  refine congrArg (fun M => (-1) ^ (3 : ℕ) * A.val 1 d * Matrix.det M) ?_
  congr 1
  funext i
  fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma step54 (A : Skew6 K) (a b c d e : Fin 6) :
    (-1) ^ (4 : ℕ) * (A.val.submatrix ![1, 2, 3, 4, 5] ![a, b, c, d, e]) 0 (4 : Fin 5) * ((A.val.submatrix ![1, 2, 3, 4, 5] ![a, b, c, d, e]).submatrix Fin.succ (4 : Fin 5).succAbove).det =
    (-1) ^ 4 * A.val 1 e * (A.val.submatrix ![2, 3, 4, 5] ![a, b, c, d]).det := by
  rw [Matrix.submatrix_submatrix]
  refine congrArg (fun M => (-1) ^ (4 : ℕ) * A.val 1 e * Matrix.det M) ?_
  congr 1
  funext i
  fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma expand5 (A : Skew6 K) (a b c d e : Fin 6) : (A.val.submatrix ![1, 2, 3, 4, 5] ![a, b, c, d, e]).det =
    (-1) ^ 0 * A.val 1 a * (A.val.submatrix ![2, 3, 4, 5] ![b, c, d, e]).det + ((-1) ^ 1 * A.val 1 b * (A.val.submatrix ![2, 3, 4, 5] ![a, c, d, e]).det + ((-1) ^ 2 * A.val 1 c * (A.val.submatrix ![2, 3, 4, 5] ![a, b, d, e]).det + ((-1) ^ 3 * A.val 1 d * (A.val.submatrix ![2, 3, 4, 5] ![a, b, c, e]).det + ((-1) ^ 4 * A.val 1 e * (A.val.submatrix ![2, 3, 4, 5] ![a, b, c, d]).det)))) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  exact (congrArg₂ (· + ·) (step50 A a b c d e) (congrArg₂ (· + ·) (step51 A a b c d e) (congrArg₂ (· + ·) (step52 A a b c d e) (congrArg₂ (· + ·) (step53 A a b c d e) (step54 A a b c d e)))))
lemma minor01234 (A : Skew6 K) :
    (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 1, 2, 3, 4]).det =
    -((A.val 0 1 * (A.val 2 3 * A.val 4 5 - A.val 2 4 * A.val 3 5 + A.val 2 5 * A.val 3 4) - A.val 0 2 * (A.val 1 3 * A.val 4 5 - A.val 1 4 * A.val 3 5 + A.val 1 5 * A.val 3 4) + A.val 0 3 * (A.val 1 2 * A.val 4 5 - A.val 1 4 * A.val 2 5 + A.val 1 5 * A.val 2 4) - A.val 0 4 * (A.val 1 2 * A.val 3 5 - A.val 1 3 * A.val 2 5 + A.val 1 5 * A.val 2 3) + A.val 0 5 * (A.val 1 2 * A.val 3 4 - A.val 1 3 * A.val 2 4 + A.val 1 4 * A.val 2 3)) * (A.val 1 2 * A.val 3 4 - A.val 1 3 * A.val 2 4 + A.val 1 4 * A.val 2 3)) := by
  rw [expand5]
  simp only [minorabcd]
  simp only [diag, flipEntry A 0 1, flipEntry A 0 2, flipEntry A 0 3, flipEntry A 0 4, flipEntry A 0 5, flipEntry A 1 2, flipEntry A 1 3, flipEntry A 1 4, flipEntry A 1 5, flipEntry A 2 3, flipEntry A 2 4, flipEntry A 2 5, flipEntry A 3 4, flipEntry A 3 5, flipEntry A 4 5]
  ring
lemma minor01235 (A : Skew6 K) :
    (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 1, 2, 3, 5]).det =
    -((A.val 0 1 * (A.val 2 3 * A.val 4 5 - A.val 2 4 * A.val 3 5 + A.val 2 5 * A.val 3 4) - A.val 0 2 * (A.val 1 3 * A.val 4 5 - A.val 1 4 * A.val 3 5 + A.val 1 5 * A.val 3 4) + A.val 0 3 * (A.val 1 2 * A.val 4 5 - A.val 1 4 * A.val 2 5 + A.val 1 5 * A.val 2 4) - A.val 0 4 * (A.val 1 2 * A.val 3 5 - A.val 1 3 * A.val 2 5 + A.val 1 5 * A.val 2 3) + A.val 0 5 * (A.val 1 2 * A.val 3 4 - A.val 1 3 * A.val 2 4 + A.val 1 4 * A.val 2 3)) * (A.val 1 2 * A.val 3 5 - A.val 1 3 * A.val 2 5 + A.val 1 5 * A.val 2 3)) := by
  rw [expand5]
  simp only [minorabcd]
  simp only [diag, flipEntry A 0 1, flipEntry A 0 2, flipEntry A 0 3, flipEntry A 0 4, flipEntry A 0 5, flipEntry A 1 2, flipEntry A 1 3, flipEntry A 1 4, flipEntry A 1 5, flipEntry A 2 3, flipEntry A 2 4, flipEntry A 2 5, flipEntry A 3 4, flipEntry A 3 5]
  ring
lemma minor01245 (A : Skew6 K) :
    (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 1, 2, 4, 5]).det =
    -((A.val 0 1 * (A.val 2 3 * A.val 4 5 - A.val 2 4 * A.val 3 5 + A.val 2 5 * A.val 3 4) - A.val 0 2 * (A.val 1 3 * A.val 4 5 - A.val 1 4 * A.val 3 5 + A.val 1 5 * A.val 3 4) + A.val 0 3 * (A.val 1 2 * A.val 4 5 - A.val 1 4 * A.val 2 5 + A.val 1 5 * A.val 2 4) - A.val 0 4 * (A.val 1 2 * A.val 3 5 - A.val 1 3 * A.val 2 5 + A.val 1 5 * A.val 2 3) + A.val 0 5 * (A.val 1 2 * A.val 3 4 - A.val 1 3 * A.val 2 4 + A.val 1 4 * A.val 2 3)) * (A.val 1 2 * A.val 4 5 - A.val 1 4 * A.val 2 5 + A.val 1 5 * A.val 2 4)) := by
  rw [expand5]
  simp only [minorabcd]
  simp only [diag, flipEntry A 0 1, flipEntry A 0 2, flipEntry A 0 3, flipEntry A 0 4, flipEntry A 0 5, flipEntry A 1 2, flipEntry A 1 3, flipEntry A 1 4, flipEntry A 1 5, flipEntry A 2 3, flipEntry A 2 4, flipEntry A 2 5, flipEntry A 4 5]
  ring
lemma minor01345 (A : Skew6 K) :
    (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 1, 3, 4, 5]).det =
    -((A.val 0 1 * (A.val 2 3 * A.val 4 5 - A.val 2 4 * A.val 3 5 + A.val 2 5 * A.val 3 4) - A.val 0 2 * (A.val 1 3 * A.val 4 5 - A.val 1 4 * A.val 3 5 + A.val 1 5 * A.val 3 4) + A.val 0 3 * (A.val 1 2 * A.val 4 5 - A.val 1 4 * A.val 2 5 + A.val 1 5 * A.val 2 4) - A.val 0 4 * (A.val 1 2 * A.val 3 5 - A.val 1 3 * A.val 2 5 + A.val 1 5 * A.val 2 3) + A.val 0 5 * (A.val 1 2 * A.val 3 4 - A.val 1 3 * A.val 2 4 + A.val 1 4 * A.val 2 3)) * (A.val 1 3 * A.val 4 5 - A.val 1 4 * A.val 3 5 + A.val 1 5 * A.val 3 4)) := by
  rw [expand5]
  simp only [minorabcd]
  simp only [diag, flipEntry A 0 1, flipEntry A 0 2, flipEntry A 0 3, flipEntry A 0 4, flipEntry A 0 5, flipEntry A 1 2, flipEntry A 1 3, flipEntry A 1 4, flipEntry A 1 5, flipEntry A 3 4, flipEntry A 3 5, flipEntry A 4 5]
  ring
lemma minor02345 (A : Skew6 K) :
    (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 2, 3, 4, 5]).det =
    -((A.val 0 1 * (A.val 2 3 * A.val 4 5 - A.val 2 4 * A.val 3 5 + A.val 2 5 * A.val 3 4) - A.val 0 2 * (A.val 1 3 * A.val 4 5 - A.val 1 4 * A.val 3 5 + A.val 1 5 * A.val 3 4) + A.val 0 3 * (A.val 1 2 * A.val 4 5 - A.val 1 4 * A.val 2 5 + A.val 1 5 * A.val 2 4) - A.val 0 4 * (A.val 1 2 * A.val 3 5 - A.val 1 3 * A.val 2 5 + A.val 1 5 * A.val 2 3) + A.val 0 5 * (A.val 1 2 * A.val 3 4 - A.val 1 3 * A.val 2 4 + A.val 1 4 * A.val 2 3)) * (A.val 2 3 * A.val 4 5 - A.val 2 4 * A.val 3 5 + A.val 2 5 * A.val 3 4)) := by
  rw [expand5]
  simp only [minorabcd]
  simp only [diag, flipEntry A 0 1, flipEntry A 0 2, flipEntry A 0 3, flipEntry A 0 4, flipEntry A 0 5, flipEntry A 2 3, flipEntry A 2 4, flipEntry A 2 5, flipEntry A 3 4, flipEntry A 3 5, flipEntry A 4 5]
  ring
omit [NeZero (2 : K)] in
lemma step60 (A : Skew6 K) :
    (-1) ^ (0 : ℕ) * A.val 0 (0 : Fin 6) * (A.val.submatrix Fin.succ (0 : Fin 6).succAbove).det =
    (-1) ^ 0 * A.val 0 0 * (A.val.submatrix ![1, 2, 3, 4, 5] ![1, 2, 3, 4, 5]).det := by
  refine congrArg (fun M => (-1) ^ (0 : ℕ) * A.val 0 0 * Matrix.det M) ?_
  congr 1 <;> funext i <;> fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma step61 (A : Skew6 K) :
    (-1) ^ (1 : ℕ) * A.val 0 (1 : Fin 6) * (A.val.submatrix Fin.succ (1 : Fin 6).succAbove).det =
    (-1) ^ 1 * A.val 0 1 * (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 2, 3, 4, 5]).det := by
  refine congrArg (fun M => (-1) ^ (1 : ℕ) * A.val 0 1 * Matrix.det M) ?_
  congr 1 <;> funext i <;> fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma step62 (A : Skew6 K) :
    (-1) ^ (2 : ℕ) * A.val 0 (2 : Fin 6) * (A.val.submatrix Fin.succ (2 : Fin 6).succAbove).det =
    (-1) ^ 2 * A.val 0 2 * (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 1, 3, 4, 5]).det := by
  refine congrArg (fun M => (-1) ^ (2 : ℕ) * A.val 0 2 * Matrix.det M) ?_
  congr 1 <;> funext i <;> fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma step63 (A : Skew6 K) :
    (-1) ^ (3 : ℕ) * A.val 0 (3 : Fin 6) * (A.val.submatrix Fin.succ (3 : Fin 6).succAbove).det =
    (-1) ^ 3 * A.val 0 3 * (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 1, 2, 4, 5]).det := by
  refine congrArg (fun M => (-1) ^ (3 : ℕ) * A.val 0 3 * Matrix.det M) ?_
  congr 1 <;> funext i <;> fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma step64 (A : Skew6 K) :
    (-1) ^ (4 : ℕ) * A.val 0 (4 : Fin 6) * (A.val.submatrix Fin.succ (4 : Fin 6).succAbove).det =
    (-1) ^ 4 * A.val 0 4 * (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 1, 2, 3, 5]).det := by
  refine congrArg (fun M => (-1) ^ (4 : ℕ) * A.val 0 4 * Matrix.det M) ?_
  congr 1 <;> funext i <;> fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma step65 (A : Skew6 K) :
    (-1) ^ (5 : ℕ) * A.val 0 (5 : Fin 6) * (A.val.submatrix Fin.succ (5 : Fin 6).succAbove).det =
    (-1) ^ 5 * A.val 0 5 * (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 1, 2, 3, 4]).det := by
  refine congrArg (fun M => (-1) ^ (5 : ℕ) * A.val 0 5 * Matrix.det M) ?_
  congr 1 <;> funext i <;> fin_cases i <;> rfl
omit [NeZero (2 : K)] in
lemma expand6 (A : Skew6 K) : A.val.det =
    (-1) ^ 0 * A.val 0 0 * (A.val.submatrix ![1, 2, 3, 4, 5] ![1, 2, 3, 4, 5]).det + ((-1) ^ 1 * A.val 0 1 * (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 2, 3, 4, 5]).det + ((-1) ^ 2 * A.val 0 2 * (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 1, 3, 4, 5]).det + ((-1) ^ 3 * A.val 0 3 * (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 1, 2, 4, 5]).det + ((-1) ^ 4 * A.val 0 4 * (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 1, 2, 3, 5]).det + ((-1) ^ 5 * A.val 0 5 * (A.val.submatrix ![1, 2, 3, 4, 5] ![0, 1, 2, 3, 4]).det))))) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  exact (congrArg₂ (· + ·) (step60 A ) (congrArg₂ (· + ·) (step61 A ) (congrArg₂ (· + ·) (step62 A ) (congrArg₂ (· + ·) (step63 A ) (congrArg₂ (· + ·) (step64 A ) (step65 A ))))))
lemma minor012345 (A : Skew6 K) :
    A.val.det =
    (A.val 0 1 * (A.val 2 3 * A.val 4 5 - A.val 2 4 * A.val 3 5 + A.val 2 5 * A.val 3 4) - A.val 0 2 * (A.val 1 3 * A.val 4 5 - A.val 1 4 * A.val 3 5 + A.val 1 5 * A.val 3 4) + A.val 0 3 * (A.val 1 2 * A.val 4 5 - A.val 1 4 * A.val 2 5 + A.val 1 5 * A.val 2 4) - A.val 0 4 * (A.val 1 2 * A.val 3 5 - A.val 1 3 * A.val 2 5 + A.val 1 5 * A.val 2 3) + A.val 0 5 * (A.val 1 2 * A.val 3 4 - A.val 1 3 * A.val 2 4 + A.val 1 4 * A.val 2 3)) ^ 2 := by
  rw [expand6]
  rw [diag A 0, mul_zero, zero_mul, minor02345, minor01345, minor01245, minor01235, minor01234]
  ring

lemma pfdet (A : Skew6 K) : pfaffian6 A ^ 2 = A.val.det := by
  rw [minor012345]
  congr 1
  unfold pfaffian6
  ring

omit [NeZero (2 : K)] in
lemma swap (A : Skew6 K) (x y : Fin 6 → K) :
    skewEval A y x = -skewEval A x y := by
  unfold skewEval
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [flipEntry A i j]
  ring

lemma pair (A : Skew6 K) (x y : Fin 6 → K) :
    skewPair A (wedge2 x y) = skewEval A x y := by
  have h : (∑ i, ∑ j, A.val i j * (x i * y j - y i * x j)) =
      skewEval A x y - skewEval A y x := by
    simp only [skewEval, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (2 : K)⁻¹ * (∑ i, ∑ j, A.val i j * (x i * y j - y i * x j)) = _
  rw [h, swap A x y, sub_neg_eq_add, ← two_mul, inv_mul_cancel_left₀ (NeZero.ne _)]

omit [NeZero (2 : K)] in
lemma kernelBound {V : Type} [AddCommGroup V] [Module K V] (S : Submodule K V) (T : Submodule K S)
    (F : T →ₗ[K] K × K × K × K) (h : Module.finrank K T = 6) :
    2 ≤ Module.finrank K F.ker := by
  have : FiniteDimensional K T := Module.finite_of_finrank_pos (by rw [h]; decide)
  have r := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥T)
    (V₂ := K × K × K × K) F
  have b := F.range.finrank_le
  norm_num [Module.finrank_prod] at b
  omega

omit [NeZero (2 : K)] in
lemma dimLine (L : Submodule K (Skew6 K)) (h : Module.finrank K (skewPerp L) = 6)
    (u v w z : Fin 6 → K) : 2 ≤ Module.finrank K (incidenceLine L u v w z) := by
  let f (x y : Fin 6 → K) : skewPerp L →ₗ[K] K :=
    (LinearMap.applyₗ (R := K) (M₂ := K) y).comp
      ((LinearMap.applyₗ (R := K) (M₂ := Module.Dual K (Fin 6 → K)) x).comp
        (Matrix.toBilin'.toLinearMap.comp ((Skew6 K).subtype.comp (skewPerp L).subtype)))
  let F := (f u w).prod ((f u z).prod ((f v w).prod (f v z)))
  have eq : incidenceLine L u v w z = LinearMap.ker F := by
    ext A
    rw [LinearMap.mem_ker]
    change (_ ∧ _ ∧ _ ∧ _) ↔ (f u w A, f u z A, f v w A, f v z A) = (0,0,0,0)
    have ev (x y : Fin 6 → K) : f x y A = skewEval A.val x y :=
      Matrix.toBilin'_apply A.val.val x y
    simp only [Prod.mk.injEq, ev]
  rw [eq]
  exact kernelBound (Skew6 K) (skewPerp L) F h

lemma isotropic (A : Skew6 K) (u v w z : Fin 6 → K)
    (huv : skewEval A u v = 0) (huw : skewEval A u w = 0)
    (huz : skewEval A u z = 0) (hvw : skewEval A v w = 0)
    (hvz : skewEval A v z = 0) (hwz : skewEval A w z = 0) :
    let W := Submodule.span K ({u,v,w,z} : Set (Fin 6 → K))
    W ≤ A.val.toBilin'.orthogonal W := by
  let S : Set (Fin 6 → K) := {u,v,w,z}
  have self (x : Fin 6 → K) : skewEval A x x = 0 := by
    apply (mul_eq_zero.mp (show (2 : K) * skewEval A x x = 0 by
      rw [two_mul, ← eq_neg_iff_add_eq_zero]
      exact swap A x x)).resolve_left (NeZero.ne _)
  have rev {x y : Fin 6 → K} (h : skewEval A x y = 0) : skewEval A y x = 0 := by
    rw [swap, h, neg_zero]
  have base : ∀ x ∈ S, ∀ y ∈ S, A.val.toBilin' x y = 0 := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Matrix.toBilin'_apply]
    intro x hx y hy
    change skewEval A x y = 0
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl
    · exact self _
    · exact huv
    · exact huw
    · exact huz
    · exact rev huv
    · exact self _
    · exact hvw
    · exact hvz
    · exact rev huw
    · exact rev hvw
    · exact self _
    · exact hwz
    · exact rev huz
    · exact rev hvz
    · exact rev hwz
    · exact self _
  apply Submodule.span_le.mpr
  intro y hy
  change ∀ x ∈ Submodule.span K S, A.val.toBilin' x y = 0
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact base x hx y hy
  | zero => simp
  | add x z _ _ hx hz => simp [hx, hz]
  | smul a x _ hx => simp [hx]

end OMA.Aux_mo_307481

open OMA.Aux_mo_307481

theorem OMA.solution : type_of% @OMA.S_mo_307481.main := by
  constructor
  · intro K _ _
    refine ⟨pfdet, ?_⟩
    intro L hL u v w z hi hu hw
    have vanish : ∀ A ∈ skewPerp L, skewEval A u v = 0 ∧ skewEval A w z = 0 := by
      intro A hA
      rw [← pair, ← pair]
      exact ⟨hA _ hu, hA _ hw⟩
    refine ⟨dimLine L hL u v w z, vanish, ?_⟩
    intro A hA
    obtain ⟨h1,h2⟩ := vanish A.val A.property
    have iso := isotropic A.val u v w z h1 hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 h2
    let W := Submodule.span K ({u,v,w,z} : Set (Fin 6 → K))
    have dw : Module.finrank K W = 4 := by
      have e : Set.range ![u,v,w,z] = ({u,v,w,z} : Set (Fin 6 → K)) := by
        ext x
        simp [eq_comm]
        tauto
      unfold W
      rw [← e]
      exact finrank_span_eq_card hi
    have hd : A.val.val.det = 0 := by
      by_contra hn
      have nd := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hn
      have b := Submodule.finrank_mono iso
      rw [LinearMap.BilinForm.finrank_orthogonal nd, dw] at b
      norm_num at b
    refine ⟨?_, ?_, hd⟩
    · intro x hx y hy
      exact (Matrix.toBilin'_apply A.val.val x y).symm.trans (iso hy x hx)
    · exact sq_eq_zero_iff.mp (by rw [pfdet, hd] : pfaffian6 A.val ^ 2 = 0)
  · intro H _ Λ
    have hz : Λ.b Λ.l 0 = 0 := by simpa using Λ.b_smul_right 0 Λ.l Λ.l
    dsimp only
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num only [bbfQuad, bbfBilinear, fujikiQuartic, excCurvePairing,
      Λ.b_smul_left, Λ.b_smul_right, Λ.l_deg14, hz]
    intro a b ha hb he
    subst a
    have : b = 5 := by nlinarith
    subst b
    simp
