import OMAStatements.S_mo_37779

open OMA.S_mo_37779

theorem OMA.solution : type_of% @OMA.S_mo_37779.main := by
  intro n A hA
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mem := hA.eigenvectorUnitary.2
  have hU_star : star U = U.transpose := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUU : U * U.transpose = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff.mp hU_mem)
    simpa [U, hU_star] using h
  have hUtU : U.transpose * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff'.mp hU_mem)
    simpa [U, hU_star] using h
  have hdet : |U.det| = 1 := by
    have h1 : (U * U.transpose).det = (1 : Matrix (Fin n) (Fin n) ℝ).det := congrArg Matrix.det hUU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    have hsq : U.det ^ 2 = 1 := by nlinarith
    have habs : |U.det| ^ 2 = 1 := by rw [sq_abs, hsq]
    nlinarith [abs_nonneg U.det]
  have hspec : U.transpose * A * U = Matrix.diagonal hA.eigenvalues := by
    have h := hA.spectral_theorem
    have h1 : A = U * Matrix.diagonal hA.eigenvalues * U.transpose := by
      simpa [U, hU_star, Unitary.conjStarAlgAut_apply, Function.comp_def] using h
    calc
      U.transpose * A * U = U.transpose * (U * Matrix.diagonal hA.eigenvalues * U.transpose) * U := by
        exact congrArg (fun M => U.transpose * M * U) h1
      _ = (U.transpose * U) * Matrix.diagonal hA.eigenvalues * (U.transpose * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal hA.eigenvalues := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  refine ⟨U, hUU, hUtU, hdet, fun i t => Real.exp (hA.eigenvalues i * t ^ 2), fun w => ?_⟩
  have hquad : dotProduct (U.mulVec w) (A.mulVec (U.mulVec w)) = ∑ i : Fin n, hA.eigenvalues i * (w i) ^ 2 := by
    calc
      dotProduct (U.mulVec w) (A.mulVec (U.mulVec w))
          = dotProduct w (U.transpose.mulVec (A.mulVec (U.mulVec w))) := by
            rw [Matrix.dotProduct_mulVec (v := w) (A := U.transpose), Matrix.vecMul_transpose]
      _ = dotProduct w ((U.transpose * A * U).mulVec w) := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct w ((Matrix.diagonal hA.eigenvalues).mulVec w) := by rw [hspec]
      _ = ∑ i : Fin n, hA.eigenvalues i * (w i) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
  dsimp only
  rw [hquad, Real.exp_sum]
