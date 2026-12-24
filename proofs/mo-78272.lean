import OMAStatements.S_mo_78272

open OMA.S_mo_78272

private noncomputable def mat (R : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ x 2 / R,  x 3 / R, x 0 / R, -x 1 / R;
     -x 3 / R,  x 2 / R, x 1 / R,  x 0 / R;
      x 0 / R,  x 1 / R, x 2 / R, -x 3 / R;
     -x 1 / R,  x 0 / R, x 3 / R,  x 2 / R]

private noncomputable def matInv (R : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ x 2 / R, -x 3 / R, -x 0 / R,  x 1 / R;
      x 3 / R,  x 2 / R, -x 1 / R, -x 0 / R;
     -x 0 / R, -x 1 / R,  x 2 / R,  x 3 / R;
      x 1 / R, -x 0 / R, -x 3 / R,  x 2 / R]

private lemma mat_comm_J (R : ℝ) (x : Fin 4 → ℝ) : mat R x * J = J * mat R x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, J, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma matInv_comm_J (R : ℝ) (x : Fin 4 → ℝ) : matInv R x * J = J * matInv R x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matInv, J, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma mat_det (R : ℝ) (hR : R ≠ 0) (x : Fin 4 → ℝ) (hx : Q x = -(R ^ 2)) :
    (mat R x).det = 1 := by
  have hq : x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2 - x 1 ^ 2 = R ^ 2 := by
    unfold Q at hx; linarith
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, mat,
    Matrix.submatrix, Fin.succAbove]
  field_simp [hR]
  nlinarith [sq_nonneg (x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2 - x 1 ^ 2 - R ^ 2)]

private lemma matInv_det (R : ℝ) (hR : R ≠ 0) (x : Fin 4 → ℝ) (hx : Q x = -(R ^ 2)) :
    (matInv R x).det = 1 := by
  have hq : x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2 - x 1 ^ 2 = R ^ 2 := by
    unfold Q at hx; linarith
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, matInv,
    Matrix.submatrix, Fin.succAbove]
  field_simp [hR]
  nlinarith [sq_nonneg (x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2 - x 1 ^ 2 - R ^ 2)]

private lemma mat_preserves_Q (R : ℝ) (hR : R ≠ 0) (x : Fin 4 → ℝ) (hx : Q x = -(R ^ 2))
    (v : Fin 4 → ℝ) : Q ((mat R x).mulVec v) = Q v := by
  have hq : x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2 - x 1 ^ 2 = R ^ 2 := by
    unfold Q at hx; linarith
  simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mat]
  field_simp [hR]
  linear_combination (v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) * hq

private lemma matInv_preserves_Q (R : ℝ) (hR : R ≠ 0) (x : Fin 4 → ℝ) (hx : Q x = -(R ^ 2))
    (v : Fin 4 → ℝ) : Q ((matInv R x).mulVec v) = Q v := by
  have hq : x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2 - x 1 ^ 2 = R ^ 2 := by
    unfold Q at hx; linarith
  simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matInv]
  field_simp [hR]
  linear_combination (v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) * hq

private lemma mat_mulVec_base (R : ℝ) (hR : R ≠ 0) (x : Fin 4 → ℝ) :
    (mat R x).mulVec ![0, 0, R, 0] = x := by
  ext i
  fin_cases i <;>
    simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> field_simp [hR]

private lemma matInv_mulVec_self (R : ℝ) (hR : R ≠ 0) (x : Fin 4 → ℝ) (hx : Q x = -(R ^ 2)) :
    (matInv R x).mulVec x = ![0, 0, R, 0] := by
  have hq : x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2 - x 1 ^ 2 = R ^ 2 := by
    unfold Q at hx; linarith
  ext i
  fin_cases i <;>
    simp [matInv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ring
  · ring
  · field_simp [hR]; linarith
  · ring

theorem OMA.solution : type_of% @OMA.S_mo_78272.main := by
  constructor
  · refine ⟨!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1], ⟨?_, ?_⟩, ?_⟩
    · simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
        Matrix.submatrix, Fin.succAbove]
    · intro x
      simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · intro h
      have h01 := congr_fun (congr_fun h 0) 1
      simp [J, Matrix.mul_apply, Fin.sum_univ_four] at h01
      norm_num at h01
  · intro R hR x y hx hy
    have hR0 : R ≠ 0 := ne_of_gt hR
    refine ⟨mat R y * matInv R x, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Matrix.det_mul, mat_det R hR0 y hy, matInv_det R hR0 x hx, one_mul]
    · intro v
      rw [← Matrix.mulVec_mulVec, mat_preserves_Q R hR0 y hy, matInv_preserves_Q R hR0 x hx]
    · rw [Matrix.mul_assoc, matInv_comm_J, ← Matrix.mul_assoc, mat_comm_J, Matrix.mul_assoc]
    · rw [← Matrix.mulVec_mulVec, matInv_mulVec_self R hR0 x hx, mat_mulVec_base R hR0 y]
