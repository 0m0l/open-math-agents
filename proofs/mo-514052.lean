import OMAStatements.S_mo_514052

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-514052.lean
-- The two curvature slots are different, so the (0,1) entry of the identity vanishes.
open Matrix OMA.S_mo_514052

theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr
  dsimp only
  let k := curvature r
  let v i := (r i ^ 2 - x i ^ 2 - y i ^ 2) / (2 * r i)
  let A : Mat := fun i => ![v i, k i, x i / r i, y i / r i]
  let B : Mat := fun s i => ![k i, v i, x i / r i, y i / r i] s
  have e : weight x y r = A * B := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [A, B, k, v, weight, curvature]
    field_simp
    ring
  have q (R : Mat) (h : weight x y r * R = 1) : k ⬝ᵥ (R *ᵥ k) = 0 := by
    rw [e, Matrix.mul_assoc, mul_eq_one_comm, Matrix.mul_assoc] at h
    exact congrArg (fun M : Mat => M 0 1) h
  refine ⟨fun h => ?_, fun t => ?_⟩
  · simpa only [laplacian, sub_sub_cancel] using q _ (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h))
  let M : Mat := completeLaplacian - (2 : ℝ) • (1 : Mat)
  have hm : weight x y r = M := by
    ext i j
    have hi := (hr i).ne'
    have hj := (hr j).ne'
    by_cases a : i = j
    · subst j
      simp [weight, M, completeLaplacian]
      field_simp
      ring
    · simp [weight, M, completeLaplacian, a, t i j a]
      field_simp
      ring
  have h := q ((4⁻¹ : ℝ) • M) (by
    rw [hm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, completeLaplacian, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num)
  simpa [smul_mulVec, dotProduct_smul] using h
