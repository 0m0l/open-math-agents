import OMAStatements.S_mo_151376

open Matrix Finset OMA.S_mo_151376
open scoped Matrix MatrixOrder

private def scales : Fin 4 → ℝ := ![1, 1, 2, 2]

private noncomputable def baseCov : Mat :=
  !![1, 1/2, 1, 1;
     1/2, 1, 1, 1;
     1, 1, 4, 2;
     1, 1, 2, 4]

private noncomputable def normalMatrix : Mat :=
  !![0, 2, -1, 0;
     2, 0, 0, -1;
     -1, 0, 0, 1/2;
     0, -1, 1/2, 0]

private noncomputable def sampleCov : Mat := baseCov + (1 / 16 : ℝ) • normalMatrix

private noncomputable def baseInverse : Mat :=
  !![8/5, -2/5, -1/5, -1/5;
     -2/5, 8/5, -1/5, -1/5;
     -1/5, -1/5, 2/5, -1/10;
     -1/5, -1/5, -1/10, 2/5]

private lemma base_feasible : covariance 0 scales (1 / 2) 1 = baseCov := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [covariance, scales, baseCov, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

private lemma posDef_of_lower_quadratic {M : Mat} (hSymm : Mᵀ = M)
    (hBound : ∀ x : Fin 4 → ℝ, (1 / 4 : ℝ) * (∑ i, (x i) ^ 2) ≤
      x ⬝ᵥ (M *ᵥ x)) : M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSymm
  · intro x hx
    have hCoordinate : ∃ i, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := hCoordinate
    have hS : 0 < ∑ j : Fin 4, (x j) ^ 2 :=
      (sq_pos_of_ne_zero hi).trans_le
        (single_le_sum (fun j _ ↦ sq_nonneg (x j)) (mem_univ i))
    simpa using (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hS).trans_le (hBound x)

private lemma last_index : Fin.succ (2 : Fin 3) = (3 : Fin 4) := by decide

private lemma base_posDef : baseCov.PosDef := by
  apply posDef_of_lower_quadratic
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [baseCov]
  · intro x
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, baseCov, last_index]
    nlinarith only [sq_nonneg (x 0 + x 1 + 2 * x 2 + 2 * x 3),
      sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private lemma sample_posDef : sampleCov.PosDef := by
  apply posDef_of_lower_quadratic
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sampleCov, baseCov, normalMatrix]
  · intro x
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, sampleCov, baseCov, normalMatrix, last_index]
    nlinarith only [sq_nonneg (x 0 + x 1 + 2 * x 2 + 2 * x 3),
      sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 3),
      sq_nonneg (x 2 + x 3), sq_nonneg (x 0), sq_nonneg (x 1),
      sq_nonneg (x 2), sq_nonneg (x 3)]

private lemma sample_data : ∃ X : Mat, empirical X = sampleCov := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp sample_posDef.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hB
  refine ⟨(2 : ℝ) • Bᵀ, ?_⟩
  rw [empirical, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul]
  norm_num
  exact hB.symm

private lemma off_diagonal (u : Fin 4 → ℝ) (r s : ℝ) {i j : Fin 4} (h : i ≠ j) :
    covariance 0 u r s i j = r * (u i * u j) := by
  simp [covariance, Matrix.diagonal_apply_ne _ h, Matrix.vecMulVec_apply]

private lemma covariance_symmetric (u : Fin 4 → ℝ) (r s : ℝ) (i j : Fin 4) :
    covariance 0 u r s i j = covariance 0 u r s j i := by
  by_cases h : i = j
  · simp [h]
  · rw [off_diagonal u r s h, off_diagonal u r s (Ne.symm h), mul_comm (u i) (u j)]

private lemma least_squares {X : Mat} (hX : empirical X = sampleCov)
    (u : Fin 4 → ℝ) (r s : ℝ) :
    loss X baseCov ≤ loss X (covariance 0 u r s) := by
  let M := covariance 0 u r s
  have hSym := covariance_symmetric u r s
  have hMinor : M 0 1 * M 2 3 = M 0 2 * M 1 3 := by
    change covariance 0 u r s 0 1 * covariance 0 u r s 2 3 =
      covariance 0 u r s 0 2 * covariance 0 u r s 1 3
    rw [off_diagonal u r s (by decide : (0 : Fin 4) ≠ 1),
      off_diagonal u r s (by decide : (2 : Fin 4) ≠ 3),
      off_diagonal u r s (by decide : (0 : Fin 4) ≠ 2),
      off_diagonal u r s (by decide : (1 : Fin 4) ≠ 3)]
    ring
  change loss X baseCov ≤ loss X M
  simp only [loss, hX]
  norm_num [Fin.sum_univ_succ, sampleCov, baseCov, normalMatrix, last_index]
  have h01 : M 1 0 = M 0 1 := hSym 1 0
  have h02 : M 2 0 = M 0 2 := hSym 2 0
  have h03 : M 3 0 = M 0 3 := hSym 3 0
  have h12 : M 2 1 = M 1 2 := hSym 2 1
  have h13 : M 3 1 = M 1 3 := hSym 3 1
  have h23 : M 3 2 = M 2 3 := hSym 3 2
  simp only [h01, h02, h03, h12, h13, h23]
  nlinarith only [hMinor, sq_nonneg (M 0 0 - 1), sq_nonneg (M 1 1 - 1),
    sq_nonneg (M 2 2 - 4), sq_nonneg (M 3 3 - 4),
    sq_nonneg (M 0 3 - 1), sq_nonneg (M 1 2 - 1),
    sq_nonneg (M 0 1 - 1/2), sq_nonneg (M 2 3 - 2),
    sq_nonneg (M 0 2 - 1), sq_nonneg (M 1 3 - 1),
    sq_nonneg (M 0 1 - 1/2 + (M 2 3 - 2)),
    sq_nonneg (M 0 2 - 1 - (M 1 3 - 1))]

private lemma inverse_eq : baseCov⁻¹ = baseInverse := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [baseCov, baseInverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma trace_inverse_sample : (baseCov⁻¹ * sampleCov).trace = 631 / 160 := by
  rw [inverse_eq]
  norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, sampleCov, baseCov, normalMatrix,
    baseInverse]

private noncomputable def scale : ℝ := 631 / 640
private lemma scale_pos : 0 < scale := by norm_num [scale]

private lemma scaled_feasible :
    covariance 0 (fun i ↦ Real.sqrt scale * scales i) (1 / 2) 1 = scale • baseCov := by
  have hSq := Real.sq_sqrt scale_pos.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [covariance, scales, baseCov, Matrix.diagonal_apply, Matrix.vecMulVec_apply] <;>
    nlinarith [hSq]

private lemma likelihood_sample {X : Mat} (hX : empirical X = sampleCov) (A : Mat) :
    logLikelihood X A = -4 * Real.log A.det - 4 * (A⁻¹ * sampleCov).trace := by
  have hData : X * Xᵀ = (4 : ℝ) • sampleCov := by
    simpa [empirical, smul_smul] using congrArg (fun M : Mat ↦ (4 : ℝ) • M) hX
  rw [logLikelihood, Matrix.trace_mul_cycle, Matrix.trace_mul_comm, hData,
    Matrix.mul_smul, Matrix.trace_smul]
  rfl

private lemma likelihood_improves {X : Mat} (hX : empirical X = sampleCov) :
    logLikelihood X baseCov < logLikelihood X (scale • baseCov) := by
  have hDetUnit := (Matrix.isUnit_iff_isUnit_det baseCov).mp base_posDef.isUnit
  have hInv : (scale • baseCov)⁻¹ = scale⁻¹ • baseCov⁻¹ :=
    Matrix.inv_smul' _ (Units.mk0 scale scale_pos.ne') hDetUnit
  rw [likelihood_sample hX, likelihood_sample hX, Matrix.det_smul, Fintype.card_fin,
    Real.log_mul (pow_ne_zero _ scale_pos.ne') hDetUnit.ne_zero, Real.log_pow,
    hInv, Matrix.smul_mul, Matrix.trace_smul, trace_inverse_sample]
  have hLog : Real.log scale < scale - 1 :=
    Real.log_lt_sub_one_of_pos scale_pos (by norm_num [scale])
  change Real.log (631 / 640 : ℝ) < (631 / 640 : ℝ) - 1 at hLog
  norm_num [scale]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_151376.main := by
  obtain ⟨X, hX⟩ := sample_data
  refine ⟨0, X, scales, (fun i ↦ Real.sqrt scale * scales i), 1 / 2, 1, 1 / 2, 1, ?_⟩
  rw [base_feasible, scaled_feasible]
  exact ⟨base_posDef, base_posDef.smul scale_pos,
    fun u r s _ ↦ least_squares hX u r s, likelihood_improves hX⟩
