import OMAStatements.S_arxiv_2104_15128

open OMA.S_arxiv_2104_15128 Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main := by
  intro A B ι _ _ _ _ _ b T N
  set p := normPolynomial b T N with hp
  have hev : ∀ x : A, p.eval x = Matrix.det (Algebra.leftMulMatrix b (x • N + T ^ 2)) := by
    intro x
    rw [← Polynomial.coe_evalRingHom, hp, normPolynomial, RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, map_add, map_smul]
    ring
  have h0 : p.coeff 0 = Algebra.norm A T ^ 2 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hev, zero_smul, zero_add,
      ← Algebra.norm_eq_matrix_det, map_pow]
  have e : (-4 : A) • N + T ^ 2 = T ^ 2 - 4 * N := by
    rw [Algebra.smul_def, map_neg, map_ofNat]; ring
  have h4 : p.eval (-4) = Algebra.norm A (T ^ 2 - 4 * N) := by
    rw [hev, e, ← Algebra.norm_eq_matrix_det]
  have hd := congrArg (Polynomial.eval (-4 : A)) (divX_mul_X_add p)
  simp only [eval_add, eval_mul, eval_X, eval_C] at hd
  rw [← h4, ← hd, h0]
  ring
