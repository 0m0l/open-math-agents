import OMAStatements.S_mo_440464

open OMA.S_mo_440464

private lemma scaled_total (c : ℝ) (A : M) :
    totalSq (columns (c • A)) = c ^ 2 * totalSq (columns A) := by
  simp [totalSq, columns, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma det_columns (A : M) :
    A.det = dotProduct (columns A 0) (crossProduct (columns A 1) (columns A 2)) := by
  rw [triple_product_eq_det, ← Matrix.det_transpose A]
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_440464.main := by
  refine ⟨?_, ?_, ?_, ?_, det_columns, ?_⟩
  · intro A hA
    let E := totalSq (columns A)
    have hE : 0 < E := by
      refine lt_of_le_of_ne (by dsimp [E, totalSq]; positivity) fun hz => hA ?_
      have cols := (Fintype.sum_eq_zero_iff_of_nonneg
        (fun j => show 0 ≤ ∑ i, (A i j) ^ 2 by positivity)).mp hz.symm
      ext i j
      have hcol : ∑ i, (A i j) ^ 2 = 0 := congrFun cols j
      simp [pow_two, Finset.sum_mul_self_eq_zero_iff] at hcol
      exact hcol i
    refine ⟨(Real.sqrt E)⁻¹ • A, ⟨_, inv_ne_zero (Real.sqrt_pos.mpr hE).ne', rfl⟩, ?_⟩
    rw [scaled_total, inv_pow, Real.sq_sqrt hE.le, inv_mul_cancel₀ hE.ne']
  · intro v hv
    refine ⟨Matrix.transpose (v : M), ?_, rfl⟩
    intro h
    have hz : v = 0 := Matrix.transpose_eq_zero.mp h
    simp [hz, totalSq] at hv
  · intro B C hB hC
    change Projective B C ↔ C.transpose = B.transpose ∨ C.transpose = (-B).transpose
    simp only [Matrix.transpose_inj]
    constructor
    · rintro ⟨c, _, rfl⟩
      rw [scaled_total, hB, mul_one] at hC
      rcases sq_eq_one_iff.mp hC with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, one_ne_zero, by simp⟩
      · exact ⟨-1, by norm_num, by simp⟩
  · intro A x
    ext i
    simp [Matrix.mulVec, dotProduct, columns, Finset.sum_apply, mul_comm]
  · intro A t
    have col (j : Fin 3) : columns (Matrix.scalar _ t - A) j = shifted A t j := by
      change (Matrix.diagonal (fun _ : Fin 3 => t)).col j - A.col j = Pi.single j t - A.col j
      rw [Matrix.col_diagonal]
    rw [Matrix.eval_charpoly, det_columns, col, col, col]
