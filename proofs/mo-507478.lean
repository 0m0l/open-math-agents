import OMAStatements.S_mo_507478

open OMA.S_mo_507478

namespace OMA.P_mo_507478

open Filter Matrix BigOperators
open scoped ENNReal Matrix.Norms.Frobenius Topology unitInterval ComplexOrder

section BasicMatrix

variable {n : ℕ}

lemma sqrt_n_pos (n : ℕ) : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) :=
  Real.sqrt_pos.mpr (by positivity)

lemma sq_sqrt_n (n : ℕ) : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 :=
  Real.sq_sqrt (by positivity)

lemma frobenius_norm_sq (A : Mat n) :
    ‖A‖ ^ 2 = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

lemma frobenius_norm_sq_eq_trace (A : Mat n) :
    ((‖A‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
  rw [frobenius_norm_sq, Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma frobenius_norm_sq_eq_re_trace (A : Mat n) :
    ‖A‖ ^ 2 = ((Aᴴ * A).trace).re := by
  have h := congr_arg Complex.re (frobenius_norm_sq_eq_trace A)
  rw [Complex.ofReal_re] at h
  exact h

lemma frobenius_norm_left_defect_eq_right (A : Mat n) :
    ‖A * Aᴴ - 1‖ = ‖Aᴴ * A - 1‖ := by
  have h1 : ‖A * Aᴴ - 1‖ ^ 2 = ‖Aᴴ * A - 1‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
    have hL : (A * Aᴴ - 1)ᴴ = A * Aᴴ - 1 := by simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
    have hR : (Aᴴ * A - 1)ᴴ = Aᴴ * A - 1 := by simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
    rw [hL, hR]
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.trace_sub]
    have htr1 : (A * Aᴴ).trace = (Aᴴ * A).trace := Matrix.trace_mul_comm A Aᴴ
    have htr2 : (A * Aᴴ * (A * Aᴴ)).trace = (Aᴴ * A * (Aᴴ * A)).trace := by
      calc (A * Aᴴ * (A * Aᴴ)).trace
          = (A * (Aᴴ * A * Aᴴ)).trace := by simp [Matrix.mul_assoc]
        _ = (Aᴴ * A * Aᴴ * A).trace := Matrix.trace_mul_comm A (Aᴴ * A * Aᴴ)
        _ = (Aᴴ * A * (Aᴴ * A)).trace := by simp [Matrix.mul_assoc]
    rw [htr1, htr2]
  nlinarith [norm_nonneg (A * Aᴴ - 1), norm_nonneg (Aᴴ * A - 1)]

lemma toEuclideanLin_apply_eq (A : Mat n) (v : EuclideanSpace ℂ (Fin (n + 1))) (i : Fin (n + 1)) :
    (A.toEuclideanLin v) i = (A *ᵥ v.ofLp) i := by
  simp [Matrix.toLpLin_apply]

lemma inner_toEuclideanLin_left (A : Mat n) (u w : EuclideanSpace ℂ (Fin (n + 1))) :
    inner ℂ u (A.toEuclideanLin w) = inner ℂ (Aᴴ.toEuclideanLin u) w := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, toEuclideanLin_apply_eq,
    Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, Complex.star_def,
    map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma norm_sq_toEuclideanLin_eq_inner (A : Mat n) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ((‖A.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v ((Aᴴ * A).toEuclideanLin v) := by
  have hcomp : (Aᴴ * A).toEuclideanLin v = Aᴴ.toEuclideanLin (A.toEuclideanLin v) := by
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hcomp, inner_toEuclideanLin_left, Matrix.conjTranspose_conjTranspose, Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (A.toEuclideanLin v)).symm

lemma frobenius_norm_sq_eq_sum_orthonormalBasis (A : Mat n)
    (b : OrthonormalBasis (Fin (n + 1)) ℂ (EuclideanSpace ℂ (Fin (n + 1)))) :
    ‖A‖ ^ 2 = ∑ j : Fin (n + 1), ‖A.toEuclideanLin (b j)‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [frobenius_norm_sq_eq_trace, Complex.ofReal_sum]
  have h1 : ∀ j, ((‖A.toEuclideanLin (b j)‖ ^ 2 : ℝ) : ℂ) = inner ℂ (b j) ((Aᴴ * A).toEuclideanLin (b j)) :=
    fun j => norm_sq_toEuclideanLin_eq_inner A (b j)
  simp_rw [h1]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis (Aᴴ * A).toEuclideanLin = Aᴴ * A := by
    ext i j
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      toEuclideanLin_apply_eq, Matrix.mulVec, EuclideanSpace.basisFun_apply, Pi.single_apply]
    simp
  conv_lhs => rw [← hM]
  rw [← LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis,
    LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

lemma frobenius_norm_mul_le_op_left (A B : Mat n) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖A.toEuclideanLin v‖ ≤ C * ‖v‖) :
    ‖A * B‖ ≤ C * ‖B‖ := by
  have hsq : ‖A * B‖ ^ 2 ≤ (C * ‖B‖) ^ 2 := by
    rw [mul_pow, frobenius_norm_sq_eq_sum_orthonormalBasis (A * B) (EuclideanSpace.basisFun (Fin (n + 1)) ℂ),
      frobenius_norm_sq_eq_sum_orthonormalBasis B (EuclideanSpace.basisFun (Fin (n + 1)) ℂ),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcomp : (A * B).toEuclideanLin (EuclideanSpace.basisFun (Fin (n + 1)) ℂ j) =
        A.toEuclideanLin (B.toEuclideanLin (EuclideanSpace.basisFun (Fin (n + 1)) ℂ j)) := by
      ext i; simp [Matrix.toLpLin_apply]
    rw [hcomp]
    have hle := hA (B.toEuclideanLin (EuclideanSpace.basisFun (Fin (n + 1)) ℂ j))
    nlinarith [norm_nonneg (A.toEuclideanLin (B.toEuclideanLin (EuclideanSpace.basisFun (Fin (n + 1)) ℂ j))),
      norm_nonneg (B.toEuclideanLin (EuclideanSpace.basisFun (Fin (n + 1)) ℂ j))]
  nlinarith [norm_nonneg (A * B), norm_nonneg B, mul_nonneg hC (norm_nonneg B)]

lemma frobenius_norm_mul_le_op_right (A B : Mat n) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖B.toEuclideanLin v‖ ≤ C * ‖v‖) :
    ‖A * B‖ ≤ ‖A‖ * C := by
  have hB' : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖Bᴴ.toEuclideanLin v‖ ≤ C * ‖v‖ := by
    intro v
    by_cases hv : ‖Bᴴ.toEuclideanLin v‖ = 0
    · rw [hv]; positivity
    · have hpos : 0 < ‖Bᴴ.toEuclideanLin v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
      have hinner : ((‖Bᴴ.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) = inner ℂ (B.toEuclideanLin (Bᴴ.toEuclideanLin v)) v := by
        have h1 : inner ℂ (Bᴴ.toEuclideanLin v) (Bᴴ.toEuclideanLin v) =
            inner ℂ (B.toEuclideanLin (Bᴴ.toEuclideanLin v)) v := by
          rw [inner_toEuclideanLin_left, Matrix.conjTranspose_conjTranspose]
        rw [← h1, Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Bᴴ.toEuclideanLin v)).symm
      have hre : ‖Bᴴ.toEuclideanLin v‖ ^ 2 ≤ ‖B.toEuclideanLin (Bᴴ.toEuclideanLin v)‖ * ‖v‖ := by
        have h1 : ‖Bᴴ.toEuclideanLin v‖ ^ 2 = ‖((‖Bᴴ.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        rw [h1, hinner]
        exact norm_inner_le_norm _ _
      have h2 := hB (Bᴴ.toEuclideanLin v)
      nlinarith [norm_nonneg v]
  calc ‖A * B‖ = ‖(A * B)ᴴ‖ := (Matrix.frobenius_norm_conjTranspose _).symm
    _ = ‖Bᴴ * Aᴴ‖ := by rw [Matrix.conjTranspose_mul]
    _ ≤ C * ‖Aᴴ‖ := frobenius_norm_mul_le_op_left Bᴴ Aᴴ C hC hB'
    _ = ‖A‖ * C := by rw [Matrix.frobenius_norm_conjTranspose, mul_comm]

lemma isContraction_conjTranspose (A : Mat n)
    (hA : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖A.toEuclideanLin v‖ ≤ ‖v‖) :
    ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖Aᴴ.toEuclideanLin v‖ ≤ ‖v‖ := by
  intro v
  by_cases hv : ‖Aᴴ.toEuclideanLin v‖ = 0
  · rw [hv]; exact norm_nonneg _
  · have hpos : 0 < ‖Aᴴ.toEuclideanLin v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    have hinner : ((‖Aᴴ.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) = inner ℂ (A.toEuclideanLin (Aᴴ.toEuclideanLin v)) v := by
      have h1 : inner ℂ (Aᴴ.toEuclideanLin v) (Aᴴ.toEuclideanLin v) =
          inner ℂ (A.toEuclideanLin (Aᴴ.toEuclideanLin v)) v := by
        rw [inner_toEuclideanLin_left, Matrix.conjTranspose_conjTranspose]
      rw [← h1, Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Aᴴ.toEuclideanLin v)).symm
    have hre : ‖Aᴴ.toEuclideanLin v‖ ^ 2 ≤ ‖A.toEuclideanLin (Aᴴ.toEuclideanLin v)‖ * ‖v‖ := by
      have h1 : ‖Aᴴ.toEuclideanLin v‖ ^ 2 = ‖((‖Aᴴ.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [h1, hinner]
      exact norm_inner_le_norm _ _
    have h2 := hA (Aᴴ.toEuclideanLin v)
    nlinarith [norm_nonneg v]

lemma frobenius_norm_le_sqrt_of_contraction (A : Mat n)
    (hA : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖A.toEuclideanLin v‖ ≤ ‖v‖) :
    ‖A‖ ≤ Real.sqrt ((n : ℝ) + 1) := by
  have h1 : ‖A‖ ^ 2 ≤ (n : ℝ) + 1 := by
    rw [frobenius_norm_sq_eq_sum_orthonormalBasis A (EuclideanSpace.basisFun (Fin (n + 1)) ℂ)]
    calc ∑ j : Fin (n + 1), ‖A.toEuclideanLin (EuclideanSpace.basisFun (Fin (n + 1)) ℂ j)‖ ^ 2
        ≤ ∑ j : Fin (n + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hle := hA (EuclideanSpace.basisFun (Fin (n + 1)) ℂ j)
          have hnorm : ‖EuclideanSpace.basisFun (Fin (n + 1)) ℂ j‖ = 1 :=
            (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).orthonormal.1 j
          rw [hnorm] at hle
          nlinarith [norm_nonneg (A.toEuclideanLin (EuclideanSpace.basisFun (Fin (n + 1)) ℂ j))]
      _ = (n : ℝ) + 1 := by simp
  rw [← sq_sqrt_n n] at h1
  nlinarith [norm_nonneg A, sqrt_n_pos n]

lemma frobenius_norm_mul_unitary_left (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (A : Mat n) :
    ‖(U : Mat n) * A‖ = ‖A‖ := by
  have hsq : ‖(U : Mat n) * A‖ ^ 2 = ‖A‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.conjTranspose_mul]
    have hU : (U : Mat n)ᴴ * (U : Mat n) = 1 := Unitary.coe_star_mul_self U
    calc (Aᴴ * (U : Mat n)ᴴ * ((U : Mat n) * A)).trace
        = (Aᴴ * ((U : Mat n)ᴴ * (U : Mat n)) * A).trace := by simp [Matrix.mul_assoc]
      _ = (Aᴴ * A).trace := by rw [hU, mul_one]
  nlinarith [norm_nonneg ((U : Mat n) * A), norm_nonneg A]

lemma frobenius_norm_mul_unitary_right (A : Mat n) (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    ‖A * (U : Mat n)‖ = ‖A‖ := by
  calc ‖A * (U : Mat n)‖ = ‖(A * (U : Mat n))ᴴ‖ := (Matrix.frobenius_norm_conjTranspose _).symm
    _ = ‖((star U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) : Mat n) * Aᴴ‖ := by
      rw [Matrix.conjTranspose_mul]; rfl
    _ = ‖Aᴴ‖ := frobenius_norm_mul_unitary_left (star U) Aᴴ
    _ = ‖A‖ := Matrix.frobenius_norm_conjTranspose A

lemma defect_sub_le (A B : Mat n)
    (hA : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖A.toEuclideanLin v‖ ≤ ‖v‖)
    (hB : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖B.toEuclideanLin v‖ ≤ ‖v‖) :
    ‖Aᴴ * A - Bᴴ * B‖ ≤ 2 * ‖A - B‖ := by
  have heq : Aᴴ * A - Bᴴ * B = Aᴴ * (A - B) + (A - B)ᴴ * B := by
    simp [mul_sub, sub_mul, Matrix.conjTranspose_sub]
  rw [heq]
  have h1 : ‖Aᴴ * (A - B)‖ ≤ 1 * ‖A - B‖ :=
    frobenius_norm_mul_le_op_left Aᴴ (A - B) 1 zero_le_one
      (fun v => by simpa using isContraction_conjTranspose A hA v)
  have h2 : ‖(A - B)ᴴ * B‖ ≤ ‖(A - B)ᴴ‖ * 1 :=
    frobenius_norm_mul_le_op_right (A - B)ᴴ B 1 zero_le_one (fun v => by simpa using hB v)
  rw [Matrix.frobenius_norm_conjTranspose] at h2
  linarith [norm_add_le (Aᴴ * (A - B)) ((A - B)ᴴ * B)]

lemma matrixAt_sub (x y : MatrixSequences) (n : ℕ) :
    matrixAt x n - matrixAt y n = Real.sqrt ((n : ℝ) + 1) • (x n - y n) := by
  simp [matrixAt, smul_sub]

lemma norm_matrixAt_sub_div_le (x y : MatrixSequences) (n : ℕ) :
    ‖matrixAt x n - matrixAt y n‖ / Real.sqrt ((n : ℝ) + 1) ≤ ‖x - y‖ := by
  rw [matrixAt_sub, norm_smul, Real.norm_of_nonneg (sqrt_n_pos n).le,
    mul_div_cancel_left₀ _ (sqrt_n_pos n).ne']
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) n

lemma isContraction_convex_comb (A B : Mat n) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hA : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖A.toEuclideanLin v‖ ≤ ‖v‖)
    (hB : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖B.toEuclideanLin v‖ ≤ ‖v‖) :
    ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖(((1 - s : ℝ) • A + s • B)).toEuclideanLin v‖ ≤ ‖v‖ := by
  intro v
  have hlin : (((1 - s : ℝ) • A + s • B)).toEuclideanLin v =
      (1 - s : ℝ) • A.toEuclideanLin v + s • B.toEuclideanLin v := by
    ext i
    simp [Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hlin]
  calc ‖(1 - s : ℝ) • A.toEuclideanLin v + s • B.toEuclideanLin v‖
      ≤ ‖(1 - s : ℝ) • A.toEuclideanLin v‖ + ‖s • B.toEuclideanLin v‖ := norm_add_le _ _
    _ = (1 - s) * ‖A.toEuclideanLin v‖ + s * ‖B.toEuclideanLin v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
    _ ≤ (1 - s) * ‖v‖ + s * ‖v‖ := by nlinarith [hA v, hB v]
    _ = ‖v‖ := by ring

lemma toEuclideanLin_one_apply (v : EuclideanSpace ℂ (Fin (n + 1))) :
    (1 : Mat n).toEuclideanLin v = v := by
  ext i; simp

lemma isContraction_unitary (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖(U : Mat n).toEuclideanLin v‖ ≤ ‖v‖ := by
  intro v
  have hsq : ‖(U : Mat n).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [norm_sq_toEuclideanLin_eq_inner, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self U,
      toEuclideanLin_one_apply]
    simp [inner_self_eq_norm_sq_to_K]
  nlinarith [norm_nonneg ((U : Mat n).toEuclideanLin v), norm_nonneg v]

end BasicMatrix

section UnitaryApprox

lemma exists_unitary_close {n : ℕ} (A : Mat n)
    (hA : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖A.toEuclideanLin v‖ ≤ ‖v‖) :
    ∃ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ, ‖(U : Mat n) - A‖ ≤ ‖Aᴴ * A - 1‖ := by
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let v := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  have hlam_nonneg : ∀ i, 0 ≤ lam i := by
    intro i
    have h1 := norm_sq_toEuclideanLin_eq_inner A (v i)
    have h2 : (Aᴴ * A).toEuclideanLin (v i) = (lam i : ℂ) • v i := by
      ext r
      simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis i) r
    rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, v.orthonormal.1 i] at h1
    have hre := congr_arg Complex.re h1
    rw [Complex.ofReal_re] at hre
    simp at hre
    exact (sq_nonneg ‖A.toEuclideanLin (v i)‖).trans_eq hre
  have hlam_le_one : ∀ i, lam i ≤ 1 := by
    intro i
    have h1 := norm_sq_toEuclideanLin_eq_inner A (v i)
    have h2 : (Aᴴ * A).toEuclideanLin (v i) = (lam i : ℂ) • v i := by
      ext r
      simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis i) r
    rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, v.orthonormal.1 i] at h1
    have hre := congr_arg Complex.re h1
    rw [Complex.ofReal_re] at hre
    simp at hre
    have hle := hA (v i)
    rw [v.orthonormal.1 i] at hle
    nlinarith [norm_nonneg (A.toEuclideanLin (v i))]
  let s : Set (Fin (n + 1)) := {i | 0 < lam i}
  let u : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun i => ((Real.sqrt (lam i))⁻¹ : ℂ) • A.toEuclideanLin (v i)
  have hu_ortho : Orthonormal ℂ (s.domRestrict u) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, u, inner_smul_left, inner_smul_right]
    have hinner : inner ℂ (A.toEuclideanLin (v i)) (A.toEuclideanLin (v j)) =
        inner ℂ (v i) ((Aᴴ * A).toEuclideanLin (v j)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        toEuclideanLin_apply_eq, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hinner]
    have h2 : (Aᴴ * A).toEuclideanLin (v j) = (lam j : ℂ) • v j := by
      ext r
      simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis j) r
    rw [h2, inner_smul_right, orthonormal_iff_ite.mp v.orthonormal i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, map_inv₀, Complex.conj_ofReal]
      have hpos : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr hi
      have hsq : (Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ) = (lam i : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hlam_nonneg i)
      have hne : (Real.sqrt (lam i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      rw [← hsq]
      field_simp [hne]
    · have hij' : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (congr_arg Subtype.val h)
      simp [hij, hij']
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) = Fintype.card (Fin (n + 1)) := by
    simp
  obtain ⟨b, hb⟩ := hu_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let Bmat : Mat n := Matrix.of fun r c => b c r
  have hBmat_unit : Bmatᴴ * Bmat = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Bmat, Matrix.of_apply, Matrix.one_apply]
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
    simpa [mul_comm] using h
  let Umat : Mat n := Bmat * (hH.eigenvectorUnitary : Mat n)ᴴ
  have hU_mem : Umat ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    calc Umatᴴ * Umat
        = (hH.eigenvectorUnitary : Mat n) * (Bmatᴴ * Bmat) * (hH.eigenvectorUnitary : Mat n)ᴴ := by
          simp [Umat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (hH.eigenvectorUnitary : Mat n) * (hH.eigenvectorUnitary : Mat n)ᴴ := by rw [hBmat_unit, mul_one]
      _ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  refine ⟨⟨Umat, hU_mem⟩, ?_⟩
  have hsq : ‖Umat - A‖ ^ 2 ≤ ‖Aᴴ * A - 1‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_orthonormalBasis (Umat - A) v,
      frobenius_norm_sq_eq_sum_orthonormalBasis (Aᴴ * A - 1) v]
    refine Finset.sum_le_sum fun i _ => ?_
    have hUv : Umat.toEuclideanLin (v i) = b i := by
      ext r
      simp only [toEuclideanLin_apply_eq, Umat, ← Matrix.mulVec_mulVec]
      have h1 : (hH.eigenvectorUnitary : Mat n)ᴴ *ᵥ (v i).ofLp = Pi.single i 1 := by
        simpa [v, Matrix.star_eq_conjTranspose] using hH.star_eigenvectorUnitary_mulVec i
      rw [h1, Matrix.mulVec_single_one]
      simp [Bmat]
    have hsub1 : (Umat - A).toEuclideanLin (v i) = b i - A.toEuclideanLin (v i) := by
      rw [map_sub, LinearMap.sub_apply, hUv]
    have hsub2 : (Aᴴ * A - 1).toEuclideanLin (v i) = (lam i - 1 : ℂ) • v i := by
      ext r
      have h2 := congr_fun (hH.mulVec_eigenvectorBasis i) r
      simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_mul, one_mul] at h2 ⊢
      simpa [v, lam] using congr_arg (fun z => z - (v i).ofLp r) h2
    rw [hsub1, hsub2, norm_smul, v.orthonormal.1 i, mul_one]
    have hnorm_rhs : ‖(lam i - 1 : ℂ)‖ = 1 - lam i := by
      rw [show (lam i - 1 : ℂ) = ((lam i - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonpos (by linarith [hlam_le_one i])]
      ring
    rw [hnorm_rhs]
    by_cases hi : 0 < lam i
    · have hbi : b i = u i := hb i hi
      have hAv : A.toEuclideanLin (v i) = (Real.sqrt (lam i) : ℂ) • b i := by
        rw [hbi]
        simp only [u, smul_smul]
        have hne : (Real.sqrt (lam i) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hi).ne'
        rw [mul_inv_cancel₀ hne, one_smul]
      rw [hAv, show b i - (Real.sqrt (lam i) : ℂ) • b i =
          ((1 : ℂ) - (Real.sqrt (lam i) : ℂ)) • b i by rw [sub_smul, one_smul],
        norm_smul, b.orthonormal.1 i, mul_one]
      have hnorm_lhs : ‖(1 : ℂ) - (Real.sqrt (lam i) : ℂ)‖ = 1 - Real.sqrt (lam i) := by
        rw [show (1 : ℂ) - (Real.sqrt (lam i) : ℂ) = ((1 - Real.sqrt (lam i) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by
            have : Real.sqrt (lam i) ≤ 1 := by
              rw [Real.sqrt_le_one]; exact hlam_le_one i
            linarith)]
      rw [hnorm_lhs]
      have hsqrt_le : Real.sqrt (lam i) ≤ 1 := Real.sqrt_le_one.mpr (hlam_le_one i)
      have hlam_le_sqrt : lam i ≤ Real.sqrt (lam i) := by
        nlinarith [Real.sq_sqrt (hlam_nonneg i), Real.sqrt_nonneg (lam i), hlam_le_one i]
      nlinarith
    · have hlam0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam_nonneg i)
      have hAv0 : A.toEuclideanLin (v i) = 0 := by
        have h1 := norm_sq_toEuclideanLin_eq_inner A (v i)
        have h2 : (Aᴴ * A).toEuclideanLin (v i) = 0 := by
          ext r
          have := congr_fun (hH.mulVec_eigenvectorBasis i) r
          simpa [Matrix.toLpLin_apply, hlam0, v, lam] using this
        rw [h2, inner_zero_right] at h1
        have hre := congr_arg Complex.re h1
        simp only [Complex.ofReal_re, Complex.zero_re] at hre
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre)
      rw [hAv0, sub_zero, b.orthonormal.1 i, hlam0]
      norm_num
  nlinarith [norm_nonneg (Umat - A), norm_nonneg (Aᴴ * A - 1)]

end UnitaryApprox

section DiagonalAverage

lemma root_of_unity_sum_eq_zero {q : ℕ} (hq : 0 < q) (m : ℤ) (hm : ¬ ((q : ℤ) ∣ m)) :
    ∑ r : Fin q, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (m : ℂ) / (q : ℂ)) = 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ))
  have hterm : ∀ r : Fin q,
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (m : ℂ) / (q : ℂ)) = z ^ (r : ℕ) := by
    intro r
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k) q]
  have hz_ne : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨k, hk⟩ := hz1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hmk : (m : ℂ) = (k : ℂ) * (q : ℂ) := by
      have : (m : ℂ) / (q : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * Real.pi * Complex.I) * ((m : ℂ) / (q : ℂ))
            = 2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
      rw [div_eq_iff hq0] at this
      exact this
    have hmk' : m = k * (q : ℤ) := by exact_mod_cast hmk
    exact hm ⟨k, by linarith⟩
  have hzq : z ^ q = 1 := by
    rw [← Complex.exp_nat_mul]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have : (q : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hq0]
    rw [this]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hgeom := mul_geom_sum z q
  rw [hzq, sub_self] at hgeom
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne
  exact (mul_eq_zero.mp hgeom).resolve_left hsub

noncomputable def diagRoot {n q : ℕ} (c : Fin (n + 1) → Fin q) : Mat n :=
  Matrix.diagonal fun i => Complex.exp (2 * Real.pi * Complex.I * ((c i : ℕ) : ℂ) / (q : ℂ))

lemma diagRoot_mem_unitary {n q : ℕ} (c : Fin (n + 1) → Fin q) :
    diagRoot c ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  simp only [diagRoot, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.star_def, Complex.star_def]
  split_ifs with h
  · rw [← Complex.exp_conj, ← Complex.exp_add]
    have : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((c i : ℕ) : ℂ) / (q : ℂ)) +
        2 * Real.pi * Complex.I * ((c i : ℕ) : ℂ) / (q : ℂ) = 0 := by
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [this, Complex.exp_zero]
  · rfl

lemma trace_pow_mul_diag {n : ℕ} (U : Mat n) (d : Fin (n + 1) → ℂ) (k : ℕ) (hk : 0 < k) :
    ((U * Matrix.diagonal d) ^ k).trace =
      ∑ f : Fin k → Fin (n + 1),
        (∏ t : Fin k, U (f t) (f ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩)) *
          (∏ t : Fin k, d (f t)) := by
  have hpow : ∀ (m : ℕ) (i j : Fin (n + 1)),
      ((U * Matrix.diagonal d) ^ (m + 1)) i j =
        ∑ g : Fin m → Fin (n + 1),
          (∏ t : Fin (m + 1),
            U (if h : t.1 = 0 then i else g ⟨t.1 - 1, by omega⟩)
              (if h : t.1 = m then j else g ⟨t.1, by omega⟩)) *
          (∏ t : Fin m, d (g t)) * d j := by
    intro m
    induction m with
    | zero =>
      intro i j
      simp [Matrix.mul_diagonal]
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih, Matrix.mul_diagonal]
      let heq : (Fin (m + 1) → Fin (n + 1)) ≃ (Fin m → Fin (n + 1)) × Fin (n + 1) :=
        { toFun := fun g => (fun t => g ⟨t.1, by omega⟩, g ⟨m, by omega⟩)
          invFun := fun p t => if h : t.1 < m then p.1 ⟨t.1, h⟩ else p.2
          left_inv := fun g => by
            ext t; by_cases h : t.1 < m
            · simp [h]
            · have : t = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show t.1 = m by omega)
              simp [this]
          right_inv := fun ⟨g, x⟩ => by
            ext t
            · simp [t.2]
            · simp }
      have hrhs : (∑ g : Fin (m + 1) → Fin (n + 1),
          ((∏ t : Fin (m + 2), U (if h : t.1 = 0 then i else g ⟨t.1 - 1, by omega⟩)
              (if h : t.1 = m + 1 then j else g ⟨t.1, by omega⟩)) *
            (∏ t : Fin (m + 1), d (g t))) * d j) =
          ∑ x : Fin (n + 1), ∑ g : Fin m → Fin (n + 1),
            ((∏ t : Fin (m + 2), U (if h : t.1 = 0 then i else heq.symm (g, x) ⟨t.1 - 1, by omega⟩)
                (if h : t.1 = m + 1 then j else heq.symm (g, x) ⟨t.1, by omega⟩)) *
              (∏ t : Fin (m + 1), d (heq.symm (g, x) t))) * d j := by
        rw [Fintype.sum_equiv heq _ (fun p =>
          ((∏ t : Fin (m + 2), U (if h : t.1 = 0 then i else heq.symm p ⟨t.1 - 1, by omega⟩)
              (if h : t.1 = m + 1 then j else heq.symm p ⟨t.1, by omega⟩)) *
            (∏ t : Fin (m + 1), d (heq.symm p t))) * d j) (fun g => by simp)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Eq.trans ?_ hrhs.symm
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hU_rhs : (∏ t : Fin (m + 2),
          U (if h : t.1 = 0 then i else heq.symm (g, x) ⟨t.1 - 1, by omega⟩)
            (if h : t.1 = m + 1 then j else heq.symm (g, x) ⟨t.1, by omega⟩)) =
          (∏ t : Fin (m + 1),
            U (if h : t.1 = 0 then i else g ⟨t.1 - 1, by omega⟩)
              (if h : t.1 = m then x else g ⟨t.1, by omega⟩)) * U x j := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_last, Fin.val_castSucc, heq, Equiv.coe_fn_symm_mk]
        congr 1
        · refine Finset.prod_congr rfl fun t _ => ?_
          have hlt : t.1 ≠ m + 1 := by omega
          simp only [hlt, ↓reduceDIte]
          by_cases ht0 : t.1 = 0
          · simp only [ht0, ↓reduceDIte]
            by_cases hm0 : 0 < m
            · have hne : (0 : ℕ) ≠ m := by omega
              simp [hm0, hne]
            · have hm0' : m = 0 := by omega
              simp [hm0']
          · have hsub : t.1 - 1 < m := by omega
            simp only [ht0, ↓reduceDIte, hsub]
            by_cases htm : t.1 < m
            · have hne : t.1 ≠ m := by omega
              simp [htm, hne]
            · have heqm : t.1 = m := by omega
              simp [heqm]
        · have hlast1 : (m + 1 : ℕ) ≠ 0 := by omega
          have hlast2 : ¬ (m + 1 - 1 < m) := by omega
          simp only [hlast1, hlast2, ↓reduceDIte]
      have hd_rhs : (∏ t : Fin (m + 1), d (heq.symm (g, x) t)) = (∏ t : Fin m, d (g t)) * d x := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_last, Fin.val_castSucc, heq, Equiv.coe_fn_symm_mk]
        have hlast3 : ¬ (m < m) := by omega
        simp only [hlast3, ↓reduceDIte]
        congr 1
        refine Finset.prod_congr rfl fun t _ => by simp [t.2]
      rw [hU_rhs, hd_rhs]
      ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [hpow m]
  let heq : (Fin (m + 1) → Fin (n + 1)) ≃ Fin (n + 1) × (Fin m → Fin (n + 1)) :=
    { toFun := fun f => (f ⟨0, by omega⟩, fun t => f ⟨t.1 + 1, by omega⟩)
      invFun := fun p t => if h : t.1 = 0 then p.1 else p.2 ⟨t.1 - 1, by omega⟩
      left_inv := fun f => by
        ext t; by_cases h : t.1 = 0
        · have : t = ⟨0, by omega⟩ := Fin.ext h; simp [this]
        · simp [h, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
      right_inv := fun ⟨i, g⟩ => by
        ext
        · simp
        · simp }
  have hrhs : (∑ f : Fin (m + 1) → Fin (n + 1),
      (∏ t : Fin (m + 1), U (f t) (f ⟨(t.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)) *
        ∏ t : Fin (m + 1), d (f t)) =
      ∑ i : Fin (n + 1), ∑ g : Fin m → Fin (n + 1),
        (∏ t : Fin (m + 1), U (heq.symm (i, g) t)
          (heq.symm (i, g) ⟨(t.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)) *
          ∏ t : Fin (m + 1), d (heq.symm (i, g) t) := by
    rw [Fintype.sum_equiv heq _ (fun p =>
      (∏ t : Fin (m + 1), U (heq.symm p t)
        (heq.symm p ⟨(t.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)) *
        ∏ t : Fin (m + 1), d (heq.symm p t)) (fun f => by simp)]
    rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ hrhs.symm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
  have hU : (∏ t : Fin (m + 1),
      U (if h : t.1 = 0 then i else g ⟨t.1 - 1, by omega⟩)
        (if h : t.1 = m then i else g ⟨t.1, by omega⟩)) =
      ∏ t : Fin (m + 1),
        U (heq.symm (i, g) t) (heq.symm (i, g) ⟨(t.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [heq, Equiv.coe_fn_symm_mk]
    congr 1
    by_cases htm : t.1 = m
    · simp [htm]
    · have hlt : t.1 + 1 < m + 1 := by omega
      simp [htm, Nat.mod_eq_of_lt hlt]
  have hd : (∏ t : Fin m, d (g t)) * d i = ∏ t : Fin (m + 1), d (heq.symm (i, g) t) := by
    rw [Fin.prod_univ_succ]
    simp only [heq, Equiv.coe_fn_symm_mk, Fin.val_zero, ↓reduceDIte, Fin.val_succ,
      Nat.succ_ne_zero, Nat.add_sub_cancel, mul_comm]
  rw [hU, mul_assoc, hd]

lemma diag_trace_second_moment {n k q : ℕ} (hk : 0 < k) (hq : k < q) (U : Mat n)
    (hU : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖U.toEuclideanLin v‖ ≤ ‖v‖) :
    ∑ c : Fin (n + 1) → Fin q, ‖((U * diagRoot c) ^ k).trace‖ ^ 2 ≤
      (q : ℝ) ^ (n + 1) * (Nat.factorial k : ℝ) * ((n : ℝ) + 1) := by
  let a : (Fin k → Fin (n + 1)) → ℂ :=
    fun f => ∏ t : Fin k, U (f t) (f ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩)
  let z : (Fin (n + 1) → Fin q) → (Fin k → Fin (n + 1)) → ℂ :=
    fun c f => ∏ t : Fin k, Complex.exp (2 * Real.pi * Complex.I * ((c (f t) : ℕ) : ℂ) / (q : ℂ))
  have htr : ∀ c, ((U * diagRoot c) ^ k).trace = ∑ f : Fin k → Fin (n + 1), a f * z c f :=
    fun c => trace_pow_mul_diag U _ k hk
  have hexpand : ((∑ c : Fin (n + 1) → Fin q, ‖((U * diagRoot c) ^ k).trace‖ ^ 2 : ℝ) : ℂ) =
      ∑ f : Fin k → Fin (n + 1), ∑ g : Fin k → Fin (n + 1),
        a f * (starRingEnd ℂ) (a g) * ∑ c : Fin (n + 1) → Fin q, z c f * (starRingEnd ℂ) (z c g) := by
    rw [Complex.ofReal_sum]
    have hnorm : ∀ c : Fin (n + 1) → Fin q, ((‖((U * diagRoot c) ^ k).trace‖ ^ 2 : ℝ) : ℂ) =
        ((U * diagRoot c) ^ k).trace * (starRingEnd ℂ) (((U * diagRoot c) ^ k).trace) := by
      intro c; rw [Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hnorm, htr, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Finset.sum_congr rfl fun c _ => by ring
  let cnt : (Fin k → Fin (n + 1)) → Fin (n + 1) → ℕ :=
    fun f x => (Finset.univ.filter fun t : Fin k => f t = x).card
  have hsum_c : ∀ f g : Fin k → Fin (n + 1),
      ∑ c : Fin (n + 1) → Fin q, z c f * (starRingEnd ℂ) (z c g) =
        if ∀ x, cnt f x = cnt g x then ((q : ℂ) ^ (n + 1)) else 0 := by
    intro f g
    have hprod : ∀ c : Fin (n + 1) → Fin q,
        z c f * (starRingEnd ℂ) (z c g) =
          ∏ x : Fin (n + 1), Complex.exp (2 * Real.pi * Complex.I * ((c x : ℕ) : ℂ) *
            (((cnt f x : ℤ) - (cnt g x : ℤ) : ℤ) : ℂ) / (q : ℂ)) := by
      intro c
      have hzf : z c f = ∏ x : Fin (n + 1),
          Complex.exp (2 * Real.pi * Complex.I * ((c x : ℕ) : ℂ) * ((cnt f x : ℕ) : ℂ) / (q : ℂ)) := by
        simp only [z]
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun x _ => ?_
        have hconst : ∀ t ∈ Finset.univ.filter (fun t : Fin k => f t = x),
            Complex.exp (2 * Real.pi * Complex.I * ((c (f t) : ℕ) : ℂ) / (q : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * ((c x : ℕ) : ℂ) / (q : ℂ)) := by
          intro t ht; rw [(Finset.mem_filter.mp ht).2]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, ← Complex.exp_nat_mul]
        congr 1; simp [cnt]; ring
      have hzg : (starRingEnd ℂ) (z c g) = ∏ x : Fin (n + 1),
          Complex.exp (-(2 * Real.pi * Complex.I * ((c x : ℕ) : ℂ) * ((cnt g x : ℕ) : ℂ) / (q : ℂ))) := by
        have hzg' : z c g = ∏ x : Fin (n + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((c x : ℕ) : ℂ) * ((cnt g x : ℕ) : ℂ) / (q : ℂ)) := by
          simp only [z]
          rw [← Finset.prod_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.prod_congr rfl fun x _ => ?_
          have hconst : ∀ t ∈ Finset.univ.filter (fun t : Fin k => g t = x),
              Complex.exp (2 * Real.pi * Complex.I * ((c (g t) : ℕ) : ℂ) / (q : ℂ)) =
                Complex.exp (2 * Real.pi * Complex.I * ((c x : ℕ) : ℂ) / (q : ℂ)) := by
            intro t ht; rw [(Finset.mem_filter.mp ht).2]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const, ← Complex.exp_nat_mul]
          congr 1; simp [cnt]; ring
        rw [hzg', map_prod]
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [← Complex.exp_conj]
        congr 1
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hzf, hzg, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hprod]
    have hps := Fintype.prod_sum (fun (x : Fin (n + 1)) (r : Fin q) =>
      Complex.exp (2 * Real.pi * Complex.I * ((r : ℕ) : ℂ) *
        (((cnt f x : ℤ) - (cnt g x : ℤ) : ℤ) : ℂ) / (q : ℂ)))
    rw [← hps]
    split_ifs with hcnt
    · have hterm : ∀ x : Fin (n + 1),
          (∑ r : Fin q, Complex.exp (2 * Real.pi * Complex.I * ((r : ℕ) : ℂ) *
            (((cnt f x : ℤ) - (cnt g x : ℤ) : ℤ) : ℂ) / (q : ℂ))) = (q : ℂ) := by
        intro x
        rw [hcnt x, sub_self]
        simp
      simp_rw [hterm]
      simp
    · push Not at hcnt
      obtain ⟨x, hx⟩ := hcnt
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      have hcnt_f : cnt f x ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      have hcnt_g : cnt g x ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      have hndvd : ¬ ((q : ℤ) ∣ ((cnt f x : ℤ) - (cnt g x : ℤ))) := by
        intro ⟨m, hm⟩
        have hm0 : m ≠ 0 := by
          intro h0; subst h0; simp at hm; exact hx (Int.ofNat.inj (sub_eq_zero.mp hm))
        have habs : (q : ℤ) ≤ |(cnt f x : ℤ) - (cnt g x : ℤ)| := by
          rw [hm, abs_mul, abs_of_pos (by omega : (0 : ℤ) < q)]
          have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
          nlinarith
        have hlt : |(cnt f x : ℤ) - (cnt g x : ℤ)| ≤ k := by
          rw [abs_le]; omega
        omega
      exact root_of_unity_sum_eq_zero (by omega) _ hndvd
  have hreal : ∑ c : Fin (n + 1) → Fin q, ‖((U * diagRoot c) ^ k).trace‖ ^ 2 ≤
      (q : ℝ) ^ (n + 1) * ∑ f : Fin k → Fin (n + 1),
        ∑ perm : Equiv.Perm (Fin k), ‖a f‖ * ‖a (fun t => f (perm t))‖ := by
    have hre := congr_arg Complex.re hexpand
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    simp_rw [hsum_c]
    have hle1 : (∑ f : Fin k → Fin (n + 1), ∑ g : Fin k → Fin (n + 1),
        a f * (starRingEnd ℂ) (a g) *
          if ∀ x, cnt f x = cnt g x then (q : ℂ) ^ (n + 1) else 0).re ≤
        ∑ f : Fin k → Fin (n + 1), ∑ g : Fin k → Fin (n + 1),
          if ∀ x, cnt f x = cnt g x then (q : ℝ) ^ (n + 1) * (‖a f‖ * ‖a g‖) else 0 := by
      simp only [Complex.re_sum]
      refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ => ?_
      split_ifs
      · calc (a f * (starRingEnd ℂ) (a g) * (q : ℂ) ^ (n + 1)).re
            ≤ ‖a f * (starRingEnd ℂ) (a g) * (q : ℂ) ^ (n + 1)‖ := Complex.re_le_norm _
          _ = (q : ℝ) ^ (n + 1) * (‖a f‖ * ‖a g‖) := by
              rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, Complex.norm_natCast]
              ring
      · simp
    refine hle1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    rw [Finset.mul_sum]
    have hsub : ∀ g : Fin k → Fin (n + 1), (∀ x, cnt f x = cnt g x) →
        ∃ perm : Equiv.Perm (Fin k), g = fun t => f (perm t) := by
      intro g hfg
      have hcard_eq : ∀ x : Fin (n + 1),
          Fintype.card {t : Fin k // g t = x} = Fintype.card {t : Fin k // f t = x} := by
        intro x
        simp only [Fintype.card_subtype]
        exact (hfg x).symm
      have heq_fiber : ∀ x, {t : Fin k // g t = x} ≃ {t : Fin k // f t = x} :=
        fun x => Fintype.equivOfCardEq (hcard_eq x)
      let e1 : Fin k ≃ Σ x : Fin (n + 1), {t : Fin k // g t = x} :=
        (Equiv.sigmaFiberEquiv g).symm
      let e2 : (Σ x : Fin (n + 1), {t : Fin k // g t = x}) ≃
          (Σ x : Fin (n + 1), {t : Fin k // f t = x}) :=
        Equiv.sigmaCongrRight heq_fiber
      let e3 : (Σ x : Fin (n + 1), {t : Fin k // f t = x}) ≃ Fin k :=
        Equiv.sigmaFiberEquiv f
      refine ⟨e1.trans (e2.trans e3), ?_⟩
      funext t
      change g t = f ((heq_fiber (g t)) ⟨t, rfl⟩).1
      exact ((heq_fiber (g t)) ⟨t, rfl⟩).2.symm
    let S : Finset (Fin k → Fin (n + 1)) := Finset.univ.filter (fun g => ∀ x, cnt f x = cnt g x)
    calc ∑ g : Fin k → Fin (n + 1),
          (if ∀ x, cnt f x = cnt g x then (q : ℝ) ^ (n + 1) * (‖a f‖ * ‖a g‖) else 0)
        = ∑ g ∈ S, (q : ℝ) ^ (n + 1) * (‖a f‖ * ‖a g‖) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ g ∈ Finset.univ.image (fun perm : Equiv.Perm (Fin k) => fun t => f (perm t)),
            (q : ℝ) ^ (n + 1) * (‖a f‖ * ‖a g‖) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro g hg
          obtain ⟨perm, rfl⟩ := hsub g (Finset.mem_filter.mp hg).2
          exact Finset.mem_image.mpr ⟨perm, Finset.mem_univ perm, rfl⟩
      _ ≤ ∑ perm : Equiv.Perm (Fin k), (q : ℝ) ^ (n + 1) * (‖a f‖ * ‖a (fun t => f (perm t))‖) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
  have hamgm : ∑ f : Fin k → Fin (n + 1), ∑ perm : Equiv.Perm (Fin k), ‖a f‖ * ‖a (fun t => f (perm t))‖ ≤
      (Nat.factorial k : ℝ) * ∑ f : Fin k → Fin (n + 1), ‖a f‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ perm : Equiv.Perm (Fin k), ∑ f : Fin k → Fin (n + 1), ‖a f‖ * ‖a (fun t => f (perm t))‖
        ≤ ∑ perm : Equiv.Perm (Fin k), ∑ f : Fin k → Fin (n + 1),
            (‖a f‖ ^ 2 + ‖a (fun t => f (perm t))‖ ^ 2) / 2 := by
          refine Finset.sum_le_sum fun perm _ => Finset.sum_le_sum fun f _ => ?_
          nlinarith [sq_nonneg (‖a f‖ - ‖a (fun t => f (perm t))‖)]
      _ = ∑ perm : Equiv.Perm (Fin k), ∑ f : Fin k → Fin (n + 1), ‖a f‖ ^ 2 := by
          refine Finset.sum_congr rfl fun perm _ => ?_
          have hbij : ∑ f : Fin k → Fin (n + 1), ‖a (fun t => f (perm t))‖ ^ 2 =
              ∑ f : Fin k → Fin (n + 1), ‖a f‖ ^ 2 :=
            Fintype.sum_equiv (Equiv.arrowCongr perm.symm (Equiv.refl _)) _ _ (fun _ => rfl)
          simp_rw [add_div]
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hbij]
          ring
      _ = (Nat.factorial k : ℝ) * ∑ f : Fin k → Fin (n + 1), ‖a f‖ ^ 2 := by
          simp [Fintype.card_perm]
  have hwalk : ∑ f : Fin k → Fin (n + 1), ‖a f‖ ^ 2 ≤ (n : ℝ) + 1 := by
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => ‖U i j‖ ^ 2
    have hP_nonneg : ∀ i j, 0 ≤ P i j := fun i j => sq_nonneg _
    have hP_row : ∀ i, ∑ j : Fin (n + 1), P i j ≤ 1 := by
      intro i
      have hU' := isContraction_conjTranspose U hU (EuclideanSpace.basisFun (Fin (n + 1)) ℂ i)
      have hnorm1 : ‖EuclideanSpace.basisFun (Fin (n + 1)) ℂ i‖ = 1 :=
        (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).orthonormal.1 i
      rw [hnorm1] at hU'
      have hsq : ‖Uᴴ.toEuclideanLin (EuclideanSpace.basisFun (Fin (n + 1)) ℂ i)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (Uᴴ.toEuclideanLin (EuclideanSpace.basisFun (Fin (n + 1)) ℂ i))]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      have heq : ∑ j : Fin (n + 1), ‖(Uᴴ.toEuclideanLin (EuclideanSpace.basisFun (Fin (n + 1)) ℂ i)) j‖ ^ 2 =
          ∑ j : Fin (n + 1), P i j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [P, toEuclideanLin_apply_eq, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          EuclideanSpace.basisFun_apply]
      rwa [heq] at hsq
    have hP_pow : ∀ m : ℕ, (∀ i j, 0 ≤ (P ^ m) i j) ∧ (∀ i, ∑ j, (P ^ m) i j ≤ 1) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun i j => by simp [Matrix.one_apply]; split_ifs <;> norm_num,
          fun i => by simp [Matrix.one_apply]⟩
      | succ m ih =>
        refine ⟨fun i j => ?_, fun i => ?_⟩
        · rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun l _ => mul_nonneg (ih.1 i l) (hP_nonneg l j)
        · simp_rw [pow_succ, Matrix.mul_apply]
          rw [Finset.sum_comm]
          calc ∑ l : Fin (n + 1), ∑ j : Fin (n + 1), (P ^ m) i l * P l j
              = ∑ l : Fin (n + 1), (P ^ m) i l * ∑ j : Fin (n + 1), P l j := by
                refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
            _ ≤ ∑ l : Fin (n + 1), (P ^ m) i l * 1 := by
                refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hP_row l) (ih.1 i l)
            _ ≤ 1 := by simpa using ih.2 i
    have htrace_eq : ∑ f : Fin k → Fin (n + 1), ‖a f‖ ^ 2 = (P ^ k).trace := by
      have h1 : ∀ f : Fin k → Fin (n + 1),
          ‖a f‖ ^ 2 = ∏ t : Fin k, P (f t) (f ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩) := by
        intro f
        simp only [a, norm_prod, Finset.prod_pow, P, Matrix.of_apply]
      simp_rw [h1]
      have h2 := trace_pow_mul_diag (U := P.map (Complex.ofReal)) (d := fun _ => 1) k hk
      simp only [Matrix.diagonal_one, mul_one, Finset.prod_const_one] at h2
      have h3 : ((P ^ k).trace : ℂ) = ((P.map Complex.ofReal) ^ k).trace := by
        have hmap : ∀ m, (P ^ m).map Complex.ofReal = (P.map Complex.ofReal) ^ m := by
          intro m; induction m with
          | zero => ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
          | succ m ih =>
            rw [pow_succ, pow_succ, ← ih]
            ext i j; simp [Matrix.mul_apply]
        rw [← hmap k]
        simp [Matrix.trace, Matrix.diag]
      apply Complex.ofReal_injective
      rw [h3, h2, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun f _ => by simp
    rw [htrace_eq]
    simp only [Matrix.trace, Matrix.diag]
    calc ∑ i : Fin (n + 1), (P ^ k) i i
        ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (P ^ k) i j :=
          Finset.sum_le_sum fun i _ =>
            Finset.single_le_sum (fun j _ => (hP_pow k).1 i j) (Finset.mem_univ i)
      _ ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => (hP_pow k).2 i
      _ = (n : ℝ) + 1 := by simp
  calc ∑ c : Fin (n + 1) → Fin q, ‖((U * diagRoot c) ^ k).trace‖ ^ 2
      ≤ (q : ℝ) ^ (n + 1) * ∑ f : Fin k → Fin (n + 1),
          ∑ perm : Equiv.Perm (Fin k), ‖a f‖ * ‖a (fun t => f (perm t))‖ := hreal
    _ ≤ (q : ℝ) ^ (n + 1) * ((Nat.factorial k : ℝ) * ∑ f : Fin k → Fin (n + 1), ‖a f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ ≤ (q : ℝ) ^ (n + 1) * ((Nat.factorial k : ℝ) * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwalk (by positivity)) (by positivity)
    _ = (q : ℝ) ^ (n + 1) * (Nat.factorial k : ℝ) * ((n : ℝ) + 1) := by ring

lemma exists_good_diag_unitary {n M L : ℕ} (hL : 0 < L)
    (Us : Fin M → Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    ∃ D : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      ∀ (j : Fin M) (r : ℕ), 1 ≤ r → r ≤ L →
        ‖(((Us j : Mat n)ᴴ * (D : Mat n)) ^ r).trace‖ / ((n : ℝ) + 1) ≤
          Real.sqrt ((M : ℝ) * (L : ℝ) * (Nat.factorial L : ℝ) / ((n : ℝ) + 1)) := by
  let q := L + 1
  have hq_pos : 0 < q := by omega
  have hsum : ∑ c : Fin (n + 1) → Fin q,
      ∑ j : Fin M, ∑ r ∈ Finset.Icc 1 L,
        ‖(((Us j : Mat n)ᴴ * diagRoot c) ^ r).trace‖ ^ 2 ≤
      (q : ℝ) ^ (n + 1) * ((M : ℝ) * (L : ℝ) * (Nat.factorial L : ℝ) * ((n : ℝ) + 1)) := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin M, ∑ c : Fin (n + 1) → Fin q, ∑ r ∈ Finset.Icc 1 L,
            ‖(((Us j : Mat n)ᴴ * diagRoot c) ^ r).trace‖ ^ 2
        = ∑ j : Fin M, ∑ r ∈ Finset.Icc 1 L, ∑ c : Fin (n + 1) → Fin q,
            ‖(((Us j : Mat n)ᴴ * diagRoot c) ^ r).trace‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ ≤ ∑ _j : Fin M, ∑ _r ∈ Finset.Icc 1 L,
            (q : ℝ) ^ (n + 1) * (Nat.factorial L : ℝ) * ((n : ℝ) + 1) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r hr => ?_
          have hr1 : 0 < r := (Finset.mem_Icc.mp hr).1
          have hrL : r ≤ L := (Finset.mem_Icc.mp hr).2
          have h1 := diag_trace_second_moment hr1 (by omega : r < q) (Us j : Mat n)ᴴ
            (isContraction_conjTranspose (Us j : Mat n) (isContraction_unitary (Us j)))
          have hfact : (Nat.factorial r : ℝ) ≤ (Nat.factorial L : ℝ) := by
            exact_mod_cast Nat.factorial_le hrL
          have hqn : 0 ≤ (q : ℝ) ^ (n + 1) := by positivity
          have hn1 : 0 ≤ (n : ℝ) + 1 := by positivity
          exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfact hqn) hn1)
      _ = (q : ℝ) ^ (n + 1) * ((M : ℝ) * (L : ℝ) * (Nat.factorial L : ℝ) * ((n : ℝ) + 1)) := by
          simp [Nat.card_Icc]; ring
  have hcard : (Fintype.card (Fin (n + 1) → Fin q) : ℝ) = (q : ℝ) ^ (n + 1) := by
    simp
  have hnonempty : (Finset.univ : Finset (Fin (n + 1) → Fin q)).Nonempty :=
    ⟨fun _ => ⟨0, hq_pos⟩, Finset.mem_univ _⟩
  have hex : ∃ c : Fin (n + 1) → Fin q,
      ∑ j : Fin M, ∑ r ∈ Finset.Icc 1 L,
        ‖(((Us j : Mat n)ᴴ * diagRoot c) ^ r).trace‖ ^ 2 ≤
      (M : ℝ) * (L : ℝ) * (Nat.factorial L : ℝ) * ((n : ℝ) + 1) := by
    by_contra h
    push Not at h
    have hgt : (q : ℝ) ^ (n + 1) * ((M : ℝ) * (L : ℝ) * (Nat.factorial L : ℝ) * ((n : ℝ) + 1)) <
        ∑ c : Fin (n + 1) → Fin q, ∑ j : Fin M, ∑ r ∈ Finset.Icc 1 L,
          ‖(((Us j : Mat n)ᴴ * diagRoot c) ^ r).trace‖ ^ 2 := by
      calc (q : ℝ) ^ (n + 1) * ((M : ℝ) * (L : ℝ) * (Nat.factorial L : ℝ) * ((n : ℝ) + 1))
          = ∑ _c : Fin (n + 1) → Fin q,
              (M : ℝ) * (L : ℝ) * (Nat.factorial L : ℝ) * ((n : ℝ) + 1) := by simp
        _ < ∑ c : Fin (n + 1) → Fin q, ∑ j : Fin M, ∑ r ∈ Finset.Icc 1 L,
              ‖(((Us j : Mat n)ᴴ * diagRoot c) ^ r).trace‖ ^ 2 :=
            Finset.sum_lt_sum_of_nonempty hnonempty fun c _ => h c
    linarith
  obtain ⟨c, hc⟩ := hex
  refine ⟨⟨diagRoot c, diagRoot_mem_unitary c⟩, fun j r hr1 hrL => ?_⟩
  have hsingle : ‖(((Us j : Mat n)ᴴ * diagRoot c) ^ r).trace‖ ^ 2 ≤
      (M : ℝ) * (L : ℝ) * (Nat.factorial L : ℝ) * ((n : ℝ) + 1) := by
    have h1 : ‖(((Us j : Mat n)ᴴ * diagRoot c) ^ r).trace‖ ^ 2 ≤
        ∑ r' ∈ Finset.Icc 1 L, ‖(((Us j : Mat n)ᴴ * diagRoot c) ^ r').trace‖ ^ 2 :=
      Finset.single_le_sum (f := fun r' => ‖(((Us j : Mat n)ᴴ * diagRoot c) ^ r').trace‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_Icc.mpr ⟨hr1, hrL⟩)
    have h2 : ∑ r' ∈ Finset.Icc 1 L, ‖(((Us j : Mat n)ᴴ * diagRoot c) ^ r').trace‖ ^ 2 ≤
        ∑ j' : Fin M, ∑ r' ∈ Finset.Icc 1 L, ‖(((Us j' : Mat n)ᴴ * diagRoot c) ^ r').trace‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun j' => ∑ r' ∈ Finset.Icc 1 L, ‖(((Us j' : Mat n)ᴴ * diagRoot c) ^ r').trace‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Real.sqrt_sq (div_nonneg (norm_nonneg _) hn1.le)]
  apply Real.sqrt_le_sqrt
  rw [div_pow, div_le_div_iff₀ (pow_pos hn1 2) hn1]
  nlinarith

end DiagonalAverage

section SpectralCount

lemma centralBinom_div_four_pow_le (L : ℕ) :
    ((Nat.choose (2 * L) L : ℝ) / (4 : ℝ) ^ L) ≤ 1 / Real.sqrt (2 * (L : ℝ) + 1) := by
  have hsq : ((Nat.choose (2 * L) L : ℝ) / (4 : ℝ) ^ L) ^ 2 * (2 * (L : ℝ) + 1) ≤ 1 := by
    induction L with
    | zero => norm_num
    | succ L ih =>
      have hrec : Nat.choose (2 * (L + 1)) (L + 1) * (L + 1) =
          Nat.choose (2 * L) L * (2 * (2 * L + 1)) := by
        have h1 : (L + 1) * Nat.choose (2 * L + 2) (L + 1) =
            (2 * L + 2) * Nat.choose (2 * L + 1) L := by
          have := Nat.add_one_mul_choose_eq (2 * L + 1) L
          linarith
        have h2 : (L + 1) * Nat.choose (2 * L + 1) L =
            (2 * L + 1) * Nat.choose (2 * L) L := by
          have hsym : Nat.choose (2 * L + 1) L = Nat.choose (2 * L + 1) (L + 1) := by
            rw [← Nat.choose_symm (by omega : L ≤ 2 * L + 1)]
            congr 1; omega
          rw [hsym]
          have := Nat.add_one_mul_choose_eq (2 * L) L
          linarith
        have h3 : (L + 1) * ((L + 1) * Nat.choose (2 * (L + 1)) (L + 1)) =
            (L + 1) * (Nat.choose (2 * L) L * (2 * (2 * L + 1))) := by
          have h2L : 2 * (L + 1) = 2 * L + 2 := by omega
          rw [h2L, h1]
          nlinarith
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos L) (by linarith)
      have hrecR : (Nat.choose (2 * (L + 1)) (L + 1) : ℝ) =
          (Nat.choose (2 * L) L : ℝ) * (2 * (2 * (L : ℝ) + 1)) / ((L : ℝ) + 1) := by
        have h1 : (Nat.choose (2 * (L + 1)) (L + 1) : ℝ) * ((L : ℝ) + 1) =
            (Nat.choose (2 * L) L : ℝ) * (2 * (2 * (L : ℝ) + 1)) := by
          exact_mod_cast hrec
        rw [eq_div_iff (by positivity : ((L : ℝ) + 1) ≠ 0)]
        exact h1
      rw [hrecR, pow_succ (4 : ℝ) L, Nat.cast_add, Nat.cast_one]
      have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      have h2L1 : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
      have hratio : ((2 * (2 * (L : ℝ) + 1)) / ((L : ℝ) + 1) / 4) ^ 2 *
          (2 * ((L : ℝ) + 1) + 1) ≤ 2 * (L : ℝ) + 1 := by
        have hnum : (2 * (L : ℝ) + 1) ^ 2 * (2 * (L : ℝ) + 3) ≤
            (2 * (L : ℝ) + 1) * (2 * ((L : ℝ) + 1)) ^ 2 := by nlinarith
        have hden : (0 : ℝ) < (2 * ((L : ℝ) + 1)) ^ 2 := by positivity
        calc ((2 * (2 * (L : ℝ) + 1)) / ((L : ℝ) + 1) / 4) ^ 2 * (2 * ((L : ℝ) + 1) + 1)
            = (2 * (L : ℝ) + 1) ^ 2 * (2 * (L : ℝ) + 3) / (2 * ((L : ℝ) + 1)) ^ 2 := by
              field_simp; ring
          _ ≤ (2 * (L : ℝ) + 1) * (2 * ((L : ℝ) + 1)) ^ 2 / (2 * ((L : ℝ) + 1)) ^ 2 :=
              div_le_div_of_nonneg_right hnum hden.le
          _ = 2 * (L : ℝ) + 1 := mul_div_cancel_right₀ _ hden.ne'
      calc ((Nat.choose (2 * L) L : ℝ) * (2 * (2 * (L : ℝ) + 1)) / ((L : ℝ) + 1) /
              ((4 : ℝ) ^ L * 4)) ^ 2 * (2 * ((L : ℝ) + 1 : ℝ) + 1)
          = ((Nat.choose (2 * L) L : ℝ) / (4 : ℝ) ^ L) ^ 2 *
              (((2 * (2 * (L : ℝ) + 1)) / ((L : ℝ) + 1) / 4) ^ 2 *
                (2 * ((L : ℝ) + 1) + 1)) := by ring
        _ ≤ ((Nat.choose (2 * L) L : ℝ) / (4 : ℝ) ^ L) ^ 2 * (2 * (L : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
        _ ≤ 1 := ih
  have hpos : 0 < Real.sqrt (2 * (L : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hpos]
  have hsq2 : (((Nat.choose (2 * L) L : ℝ) / (4 : ℝ) ^ L) * Real.sqrt (2 * (L : ℝ) + 1)) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq
  nlinarith [mul_nonneg (div_nonneg (Nat.cast_nonneg (Nat.choose (2 * L) L))
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) L)) hpos.le]

lemma jensen_hermitian_pow {n L : ℕ} (T : Mat n) (hT : T.IsHermitian)
    (hT0 : ∀ i, 0 ≤ hT.eigenvalues i) (v : EuclideanSpace ℂ (Fin (n + 1))) (hv : ‖v‖ = 1) :
    (inner ℂ v (T.toEuclideanLin v)).re ^ L ≤ (inner ℂ v ((T ^ L).toEuclideanLin v)).re := by
  let b := hT.eigenvectorBasis
  let w : Fin (n + 1) → ℝ := fun i => ‖inner ℂ (b i) v‖ ^ 2
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i => sq_nonneg _
  have hw_sum : ∑ i : Fin (n + 1), w i = 1 := by
    have h := b.sum_sq_norm_inner_right v
    rw [hv, one_pow] at h
    exact h
  have hinner_pow : ∀ m : ℕ,
      (inner ℂ v ((T ^ m).toEuclideanLin v)).re = ∑ i : Fin (n + 1), w i * (hT.eigenvalues i) ^ m := by
    intro m
    have hexp : v = ∑ i : Fin (n + 1), inner ℂ (b i) v • b i := (b.sum_repr' v).symm
    have hTm : (T ^ m).toEuclideanLin v = ∑ i : Fin (n + 1),
        (inner ℂ (b i) v * ((hT.eigenvalues i : ℂ) ^ m)) • b i := by
      conv_lhs => rw [hexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have heig : (T ^ m).toEuclideanLin (b i) = ((hT.eigenvalues i : ℂ) ^ m) • b i := by
        induction m with
        | zero => simp [toEuclideanLin_one_apply]
        | succ m ihm =>
          have hcomp : (T ^ (m + 1)).toEuclideanLin (b i) =
              T.toEuclideanLin ((T ^ m).toEuclideanLin (b i)) := by
            ext r; simp [pow_succ', Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
          rw [hcomp, ihm, map_smul]
          have h1 : T.toEuclideanLin (b i) = (hT.eigenvalues i : ℂ) • b i := by
            ext r; simpa [Matrix.toLpLin_apply] using congr_fun (hT.mulVec_eigenvectorBasis i) r
          rw [h1, smul_smul, ← pow_succ]
      rw [heig, smul_smul]
    rw [hTm, inner_sum]
    simp only [Complex.re_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconj : inner ℂ v (b i) = (starRingEnd ℂ) (inner ℂ (b i) v) := (inner_conj_symm _ _).symm
    rw [hconj]
    have hmul : inner ℂ (b i) v * (hT.eigenvalues i : ℂ) ^ m * (starRingEnd ℂ) (inner ℂ (b i) v) =
        ((w i * (hT.eigenvalues i) ^ m : ℝ) : ℂ) := by
      have : inner ℂ (b i) v * (starRingEnd ℂ) (inner ℂ (b i) v) = ((w i : ℝ) : ℂ) := by
        rw [Complex.mul_conj']; simp [w]
      calc inner ℂ (b i) v * (hT.eigenvalues i : ℂ) ^ m * (starRingEnd ℂ) (inner ℂ (b i) v)
          = (inner ℂ (b i) v * (starRingEnd ℂ) (inner ℂ (b i) v)) * ((hT.eigenvalues i : ℝ) ^ m : ℂ) := by
            push_cast; ring
        _ = ((w i : ℝ) : ℂ) * ((hT.eigenvalues i : ℝ) ^ m : ℂ) := by rw [this]
        _ = ((w i * (hT.eigenvalues i) ^ m : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, Complex.ofReal_re]
  have h1 := hinner_pow 1
  simp only [pow_one] at h1
  rw [h1, hinner_pow L]
  exact (convexOn_pow L).map_sum_le (fun i _ => hw_nonneg i) hw_sum (fun i _ => hT0 i)

end SpectralCount

section FunctionalCalculus

noncomputable def hFun (δ : ℝ) (t : ℝ) : ℝ :=
  1 / max δ (Real.sqrt (max t 0))

lemma hFun_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ hFun δ t := by
  unfold hFun
  exact div_nonneg zero_le_one (le_max_of_le_left hδ.le)

lemma hFun_le_inv {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : hFun δ t ≤ 1 / δ := by
  unfold hFun
  exact one_div_le_one_div_of_le hδ (le_max_left _ _)

lemma hFun_lipschitz {δ : ℝ} (hδ : 0 < δ) (t s : ℝ) :
    |hFun δ t - hFun δ s| ≤ (1 / (2 * δ ^ 3)) * |t - s| := by
  unfold hFun
  let a := max δ (Real.sqrt (max t 0))
  let b := max δ (Real.sqrt (max s 0))
  have ha : δ ≤ a := le_max_left _ _
  have hb : δ ≤ b := le_max_left _ _
  have ha_pos : 0 < a := lt_of_lt_of_le hδ ha
  have hb_pos : 0 < b := lt_of_lt_of_le hδ hb
  have hdiff : |1 / a - 1 / b| = |b - a| / (a * b) := by
    rw [div_sub_div _ _ ha_pos.ne' hb_pos.ne', one_mul, mul_one, abs_div,
      abs_of_pos (mul_pos ha_pos hb_pos)]
  rw [hdiff]
  have h4 : |b - a| * (2 * δ) ≤ |t - s| := by
    by_cases hs : Real.sqrt (max s 0) ≤ δ
    · by_cases ht : Real.sqrt (max t 0) ≤ δ
      · have : b = a := by simp [a, b, max_eq_left hs, max_eq_left ht]
        simp [this]
      · push Not at ht
        have ha_eq : a = Real.sqrt (max t 0) := max_eq_right ht.le
        have hb_eq : b = δ := max_eq_left hs
        rw [ha_eq, hb_eq, abs_of_neg (by linarith)]
        have hsq_t : max t 0 = Real.sqrt (max t 0) ^ 2 := (Real.sq_sqrt (le_max_right t 0)).symm
        have hsq_s : max s 0 ≤ δ ^ 2 := by
          have := Real.sq_sqrt (le_max_right s 0)
          nlinarith [Real.sqrt_nonneg (max s 0)]
        have hsub : Real.sqrt (max t 0) ^ 2 - δ ^ 2 ≤ max t 0 - max s 0 := by linarith
        have hle_abs : max t 0 - max s 0 ≤ |t - s| := by
          calc max t 0 - max s 0 ≤ |max t 0 - max s 0| := le_abs_self _
            _ ≤ |t - s| := abs_max_sub_max_le_abs t s 0
        nlinarith
    · push Not at hs
      by_cases ht : Real.sqrt (max t 0) ≤ δ
      · have hb_eq : b = Real.sqrt (max s 0) := max_eq_right hs.le
        have ha_eq : a = δ := max_eq_left ht
        rw [ha_eq, hb_eq, abs_of_pos (by linarith)]
        have hsq_s : max s 0 = Real.sqrt (max s 0) ^ 2 := (Real.sq_sqrt (le_max_right s 0)).symm
        have hsq_t : max t 0 ≤ δ ^ 2 := by
          have := Real.sq_sqrt (le_max_right t 0)
          nlinarith [Real.sqrt_nonneg (max t 0)]
        have hsub : Real.sqrt (max s 0) ^ 2 - δ ^ 2 ≤ max s 0 - max t 0 := by linarith
        have hle_abs : max s 0 - max t 0 ≤ |t - s| := by
          calc max s 0 - max t 0 ≤ |max s 0 - max t 0| := le_abs_self _
            _ ≤ |s - t| := abs_max_sub_max_le_abs s t 0
            _ = |t - s| := abs_sub_comm s t
        nlinarith
      · push Not at ht
        have ha_eq : a = Real.sqrt (max t 0) := max_eq_right ht.le
        have hb_eq : b = Real.sqrt (max s 0) := max_eq_right hs.le
        rw [ha_eq, hb_eq]
        have h2 : |Real.sqrt (max s 0) - Real.sqrt (max t 0)| *
            (Real.sqrt (max s 0) + Real.sqrt (max t 0)) = |max s 0 - max t 0| := by
          rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
          congr 1
          have hsq1 := Real.sq_sqrt (le_max_right s 0)
          have hsq2 := Real.sq_sqrt (le_max_right t 0)
          nlinarith
        have h3 : |max s 0 - max t 0| ≤ |t - s| := by
          rw [abs_sub_comm t s]
          exact abs_max_sub_max_le_abs _ _ 0
        have hsum_ge : 2 * δ ≤ Real.sqrt (max s 0) + Real.sqrt (max t 0) := by linarith
        calc |Real.sqrt (max s 0) - Real.sqrt (max t 0)| * (2 * δ)
            ≤ |Real.sqrt (max s 0) - Real.sqrt (max t 0)| *
                (Real.sqrt (max s 0) + Real.sqrt (max t 0)) :=
              mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
          _ = |max s 0 - max t 0| := h2
          _ ≤ |t - s| := h3
  have hab_ge : δ ^ 2 ≤ a * b := by nlinarith
  calc |b - a| / (a * b)
      ≤ |b - a| / δ ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ) hab_ge
    _ = (|b - a| * (2 * δ)) / (2 * δ ^ 3) := by
        have hδne : δ ≠ 0 := hδ.ne'
        field_simp [hδne]
    _ ≤ |t - s| / (2 * δ ^ 3) := div_le_div_of_nonneg_right h4 (by positivity)
    _ = 1 / (2 * δ ^ 3) * |t - s| := by ring

lemma cfc_lipschitz_frobenius {n : ℕ} (A B : Mat n) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) :
    ‖hA.cfc f - hB.cfc f‖ ≤ L * ‖A - B‖ := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let X : Mat n := (star U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) * (A - B) * V
  let Y : Mat n := (star U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) * (hA.cfc f - hB.cfc f) * V
  have hnormX : ‖X‖ = ‖A - B‖ := by
    rw [frobenius_norm_mul_unitary_right, frobenius_norm_mul_unitary_left]
  have hnormY : ‖Y‖ = ‖hA.cfc f - hB.cfc f‖ := by
    rw [frobenius_norm_mul_unitary_right, frobenius_norm_mul_unitary_left]
  have hsq : ‖Y‖ ^ 2 ≤ (L * ‖X‖) ^ 2 := by
    rw [mul_pow, frobenius_norm_sq Y, frobenius_norm_sq X, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    let W : Mat n := (U : Mat n)ᴴ * (V : Mat n)
    have hXij : X i j = ((hA.eigenvalues i - hB.eigenvalues j : ℝ) : ℂ) * W i j := by
      have hA_spec := hA.spectral_theorem
      have hB_spec := hB.spectral_theorem
      have hUA : (U : Mat n)ᴴ * A = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (U : Mat n)ᴴ := by
        conv_lhs => rw [hA_spec]
        simp only [Unitary.conjStarAlgAut_apply, ← Matrix.mul_assoc]
        have : (U : Mat n)ᴴ * (U : Mat n) = 1 := Unitary.coe_star_mul_self U
        rw [this, one_mul]; rfl
      have hBV : B * (V : Mat n) = (V : Mat n) * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
        conv_lhs => rw [hB_spec]
        simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
        have : (V : Mat n)ᴴ * (V : Mat n) = 1 := Unitary.coe_star_mul_self V
        rw [show (star (V : Mat n)) * (V : Mat n) = 1 from this, mul_one]
      have hXeq : X = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * W -
          W * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
        simp only [X, W, mul_sub, sub_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose]
        rw [hUA, Matrix.mul_assoc, Matrix.mul_assoc (U : Mat n)ᴴ, hBV]
        simp only [Matrix.mul_assoc]
      rw [hXeq]
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]
      push_cast; ring
    have hYij : Y i j = ((f (hA.eigenvalues i) - f (hB.eigenvalues j) : ℝ) : ℂ) * W i j := by
      have hUcfc : (U : Mat n)ᴴ * hA.cfc f =
          Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) * (U : Mat n)ᴴ := by
        simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Matrix.mul_assoc]
        have : (U : Mat n)ᴴ * (U : Mat n) = 1 := Unitary.coe_star_mul_self U
        rw [this, one_mul]; rfl
      have hcfcV : hB.cfc f * (V : Mat n) =
          (V : Mat n) * Matrix.diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues) := by
        simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
        have : (V : Mat n)ᴴ * (V : Mat n) = 1 := Unitary.coe_star_mul_self V
        rw [show (star (V : Mat n)) * (V : Mat n) = 1 from this, mul_one]
      have hYeq : Y = Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) * W -
          W * Matrix.diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues) := by
        simp only [Y, W, mul_sub, sub_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose]
        rw [hUcfc, Matrix.mul_assoc, Matrix.mul_assoc (U : Mat n)ᴴ, hcfcV]
        simp only [Matrix.mul_assoc]
      rw [hYeq]
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]
      push_cast; ring
    rw [hXij, hYij, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hfle := hf (hA.eigenvalues i) (hB.eigenvalues j)
    have hmul : |f (hA.eigenvalues i) - f (hB.eigenvalues j)| * ‖W i j‖ ≤
        L * (|hA.eigenvalues i - hB.eigenvalues j| * ‖W i j‖) := by
      calc |f (hA.eigenvalues i) - f (hB.eigenvalues j)| * ‖W i j‖
          ≤ (L * |hA.eigenvalues i - hB.eigenvalues j|) * ‖W i j‖ :=
            mul_le_mul_of_nonneg_right hfle (norm_nonneg _)
        _ = L * (|hA.eigenvalues i - hB.eigenvalues j| * ‖W i j‖) := by ring
    nlinarith [mul_nonneg (abs_nonneg (f (hA.eigenvalues i) - f (hB.eigenvalues j))) (norm_nonneg (W i j)),
      mul_nonneg hL (mul_nonneg (abs_nonneg (hA.eigenvalues i - hB.eigenvalues j)) (norm_nonneg (W i j)))]
  rw [hnormY, hnormX] at hsq
  nlinarith [norm_nonneg (hA.cfc f - hB.cfc f), mul_nonneg hL (norm_nonneg (A - B))]

lemma cfc_isHermitian {n : ℕ} {A : Mat n} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).IsHermitian := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.IsHermitian,
    Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hdiag : star (RCLike.ofReal ∘ f ∘ hA.eigenvalues : Fin (n + 1) → ℂ) =
      RCLike.ofReal ∘ f ∘ hA.eigenvalues := by
    funext i; simp [Pi.star_apply, Function.comp_apply]
  rw [hdiag]
  simp [Matrix.star_eq_conjTranspose]

noncomputable def phiMap {n : ℕ} (δ : ℝ) (B : Mat n) : Mat n :=
  B * (Matrix.isHermitian_conjTranspose_mul_self B).cfc (hFun δ)

lemma phiMap_contraction {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (B : Mat n) :
    ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖(phiMap δ B).toEuclideanLin v‖ ≤ ‖v‖ := by
  intro v
  have hB : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  let F := hB.cfc (hFun δ)
  have hF_herm : F.IsHermitian := cfc_isHermitian hB (hFun δ)
  have hprod : (phiMap δ B)ᴴ * (phiMap δ B) =
      Unitary.conjStarAlgAut ℂ _ hB.eigenvectorUnitary
        (Matrix.diagonal fun i => ((hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 : ℝ) : ℂ)) := by
    have h1 : (phiMap δ B)ᴴ * (phiMap δ B) = F * (Bᴴ * B) * F := by
      simp only [phiMap, Matrix.conjTranspose_mul]
      change Fᴴ * Bᴴ * (B * F) = F * (Bᴴ * B) * F
      rw [hF_herm.eq]
      simp only [Matrix.mul_assoc]
    rw [h1]
    conv_lhs => rw [hB.spectral_theorem]
    simp only [F, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
    have hU : (star (hB.eigenvectorUnitary : Mat n)) * (hB.eigenvectorUnitary : Mat n) = 1 :=
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
    congr 1
    simp only [← Matrix.mul_assoc]
    have hstep1 : Matrix.diagonal (RCLike.ofReal ∘ hFun δ ∘ hB.eigenvalues) *
        star (hB.eigenvectorUnitary : Mat n) * (hB.eigenvectorUnitary : Mat n) =
        Matrix.diagonal (RCLike.ofReal ∘ hFun δ ∘ hB.eigenvalues) := by
      rw [Matrix.mul_assoc, hU, mul_one]
    rw [hstep1, Matrix.diagonal_mul_diagonal]
    have hstep2 : Matrix.diagonal (fun i => (RCLike.ofReal ∘ hFun δ ∘ hB.eigenvalues) i * (RCLike.ofReal ∘ hB.eigenvalues) i) *
        star (hB.eigenvectorUnitary : Mat n) * (hB.eigenvectorUnitary : Mat n) =
        Matrix.diagonal (fun i => (RCLike.ofReal ∘ hFun δ ∘ hB.eigenvalues) i * (RCLike.ofReal ∘ hB.eigenvalues) i) := by
      rw [Matrix.mul_assoc, hU, mul_one]
    rw [hstep2, Matrix.diagonal_mul_diagonal]
    congr 2; funext i; simp [Function.comp_apply]; ring
  have heig_le : ∀ i, hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 ≤ 1 := by
    intro i
    have hlam0 : 0 ≤ hB.eigenvalues i := by
      have h1 := norm_sq_toEuclideanLin_eq_inner B (hB.eigenvectorBasis i)
      have h2 : (Bᴴ * B).toEuclideanLin (hB.eigenvectorBasis i) =
          (hB.eigenvalues i : ℂ) • hB.eigenvectorBasis i := by
        ext r; simpa [Matrix.toLpLin_apply] using congr_fun (hB.mulVec_eigenvectorBasis i) r
      rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hB.eigenvectorBasis.orthonormal.1 i] at h1
      have hre := congr_arg Complex.re h1
      simpa using (sq_nonneg ‖B.toEuclideanLin (hB.eigenvectorBasis i)‖).trans_eq hre
    unfold hFun
    rw [max_eq_left hlam0, one_div, inv_pow, ← div_eq_mul_inv]
    rw [div_le_one (sq_pos_of_pos (lt_of_lt_of_le hδ (le_max_left _ _)))]
    have hle : Real.sqrt (hB.eigenvalues i) ≤ max δ (Real.sqrt (hB.eigenvalues i)) := le_max_right _ _
    have hsq := Real.sq_sqrt hlam0
    nlinarith [Real.sqrt_nonneg (hB.eigenvalues i)]
  have hsq : ‖(phiMap δ B).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have h1 := congr_arg Complex.re (norm_sq_toEuclideanLin_eq_inner (phiMap δ B) v)
    simp only [Complex.ofReal_re] at h1
    rw [h1, hprod]
    let w : EuclideanSpace ℂ (Fin (n + 1)) :=
      ((star (hB.eigenvectorUnitary : Mat n))).toEuclideanLin v
    have hw_norm : ‖w‖ = ‖v‖ := by
      have hU := isContraction_unitary (star hB.eigenvectorUnitary) v
      have hU' := isContraction_unitary hB.eigenvectorUnitary w
      have hvw : (hB.eigenvectorUnitary : Mat n).toEuclideanLin w = v := by
        ext r
        simp only [w, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [← Unitary.coe_star, Unitary.coe_mul_star_self hB.eigenvectorUnitary, Matrix.one_mulVec]
      rw [hvw] at hU'
      exact le_antisymm hU hU'
    have hinner_eq : inner ℂ v ((Unitary.conjStarAlgAut ℂ _ hB.eigenvectorUnitary
        (Matrix.diagonal fun i => ((hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 : ℝ) : ℂ))).toEuclideanLin v) =
        ∑ i : Fin (n + 1), ((hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 : ℝ) : ℂ) * (‖w i‖ ^ 2 : ℂ) := by
      simp only [Unitary.conjStarAlgAut_apply]
      have hlin : ((hB.eigenvectorUnitary : Mat n) *
          Matrix.diagonal (fun i => ((hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 : ℝ) : ℂ)) *
          star (hB.eigenvectorUnitary : Mat n)).toEuclideanLin v =
          (hB.eigenvectorUnitary : Mat n).toEuclideanLin
            ((Matrix.diagonal (fun i => ((hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 : ℝ) : ℂ))).toEuclideanLin w) := by
        ext r; simp [w, toEuclideanLin_apply_eq, Matrix.mulVec_mulVec]
      rw [hlin]
      have hadj : inner ℂ v ((hB.eigenvectorUnitary : Mat n).toEuclideanLin
          ((Matrix.diagonal (fun i => ((hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 : ℝ) : ℂ))).toEuclideanLin w)) =
          inner ℂ w ((Matrix.diagonal (fun i => ((hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 : ℝ) : ℂ))).toEuclideanLin w) :=
        inner_toEuclideanLin_left (hB.eigenvectorUnitary : Mat n) v _
      rw [hadj]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        toEuclideanLin_apply_eq, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hconj : w.ofLp i * (starRingEnd ℂ) (w.ofLp i) = (‖w i‖ ^ 2 : ℂ) := by
        rw [Complex.mul_conj']
      simp only [Pi.star_apply, Complex.star_def]
      calc (((hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 : ℝ) : ℂ) * w.ofLp i) *
            (starRingEnd ℂ) (w.ofLp i)
          = ((hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 : ℝ) : ℂ) *
              (w.ofLp i * (starRingEnd ℂ) (w.ofLp i)) := by ring
        _ = _ := by rw [hconj]
    rw [hinner_eq, Complex.re_sum]
    calc ∑ i : Fin (n + 1), (((hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 : ℝ) : ℂ) * (‖w i‖ ^ 2 : ℂ)).re
        = ∑ i : Fin (n + 1), (hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2) * ‖w i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show (‖w i‖ ^ 2 : ℂ) = ((‖w i‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_mul, Complex.ofReal_re]
      _ ≤ ∑ i : Fin (n + 1), 1 * ‖w i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (heig_le i) (sq_nonneg _)
      _ = ‖w‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
      _ = ‖v‖ ^ 2 := by rw [hw_norm]
  nlinarith [norm_nonneg ((phiMap δ B).toEuclideanLin v), norm_nonneg v]

lemma phiMap_unitary {n : ℕ} {δ : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (D : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    phiMap δ (D : Mat n) = (D : Mat n) := by
  unfold phiMap
  have hD : ((D : Mat n)ᴴ * (D : Mat n)).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
  have h1 : (D : Mat n)ᴴ * (D : Mat n) = 1 := Unitary.coe_star_mul_self D
  have hcfc : hD.cfc (hFun δ) = 1 := by
    have heig : ∀ i, hD.eigenvalues i = 1 := by
      intro i
      have hvec := hD.mulVec_eigenvectorBasis i
      have hvec' : (hD.eigenvectorBasis i).ofLp = hD.eigenvalues i • (hD.eigenvectorBasis i).ofLp := by
        simpa [h1] using hvec
      have hv1 : ‖hD.eigenvectorBasis i‖ = 1 := hD.eigenvectorBasis.orthonormal.1 i
      have hne : hD.eigenvectorBasis i ≠ 0 := by intro h0; rw [h0, norm_zero] at hv1; norm_num at hv1
      have hsub : ((1 - (hD.eigenvalues i : ℂ)) • hD.eigenvectorBasis i) = 0 := by
        ext r
        have hr := congr_fun hvec' r
        simp only [Pi.smul_apply, Complex.real_smul, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hr ⊢
        linear_combination hr
      rcases smul_eq_zero.mp hsub with h0 | h0
      · exact Complex.ofReal_injective (sub_eq_zero.mp h0).symm
      · exact absurd h0 hne
    have hf1 : ∀ i, hFun δ (hD.eigenvalues i) = 1 := by
      intro i
      rw [heig i]; unfold hFun
      simp [max_eq_right hδ1]
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hFun δ ∘ hD.eigenvalues) = (1 : Mat n) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hf1]
    rw [hdiag, mul_one]
    exact Unitary.coe_mul_star_self hD.eigenvectorUnitary
  rw [hcfc, mul_one]

lemma phiMap_one_eq_self {n : ℕ} (B : Mat n)
    (hB_cont : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖B.toEuclideanLin v‖ ≤ ‖v‖) :
    phiMap 1 B = B := by
  unfold phiMap
  have hB : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have heig : ∀ i, 0 ≤ hB.eigenvalues i ∧ hB.eigenvalues i ≤ 1 := by
    intro i
    have h1 := norm_sq_toEuclideanLin_eq_inner B (hB.eigenvectorBasis i)
    have h2 : (Bᴴ * B).toEuclideanLin (hB.eigenvectorBasis i) =
        (hB.eigenvalues i : ℂ) • hB.eigenvectorBasis i := by
      ext r; simpa [Matrix.toLpLin_apply] using congr_fun (hB.mulVec_eigenvectorBasis i) r
    rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hB.eigenvectorBasis.orthonormal.1 i] at h1
    have hre := congr_arg Complex.re h1
    rw [Complex.ofReal_re] at hre
    simp at hre
    have hle := hB_cont (hB.eigenvectorBasis i)
    rw [hB.eigenvectorBasis.orthonormal.1 i] at hle
    exact ⟨by nlinarith [norm_nonneg (B.toEuclideanLin (hB.eigenvectorBasis i))],
      by nlinarith [norm_nonneg (B.toEuclideanLin (hB.eigenvectorBasis i))]⟩
  have hf1 : ∀ i, hFun 1 (hB.eigenvalues i) = 1 := by
    intro i; unfold hFun
    rw [max_eq_left (heig i).1, max_eq_left (Real.sqrt_le_one.mpr (heig i).2)]
    norm_num
  have hcfc : hB.cfc (hFun 1) = 1 := by
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hFun 1 ∘ hB.eigenvalues) = (1 : Mat n) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hf1]
    rw [hdiag, mul_one]
    exact Unitary.coe_mul_star_self hB.eigenvectorUnitary
  rw [hcfc, mul_one]

lemma phiMap_defect_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (B : Mat n) :
    let hB := Matrix.isHermitian_conjTranspose_mul_self B
    ‖(phiMap δ B)ᴴ * (phiMap δ B) - 1‖ ^ 2 ≤
      ((Finset.univ.filter fun i : Fin (n + 1) => hB.eigenvalues i < δ ^ 2).card : ℝ) := by
  intro hB
  let F := hB.cfc (hFun δ)
  have hF_herm : F.IsHermitian := cfc_isHermitian hB (hFun δ)
  have hdiff : (phiMap δ B)ᴴ * (phiMap δ B) - 1 =
      Unitary.conjStarAlgAut ℂ _ hB.eigenvectorUnitary
        (Matrix.diagonal fun i => ((hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 - 1 : ℝ) : ℂ)) := by
    have h1 : (phiMap δ B)ᴴ * (phiMap δ B) = F * (Bᴴ * B) * F := by
      simp only [phiMap, Matrix.conjTranspose_mul]
      change Fᴴ * Bᴴ * (B * F) = F * (Bᴴ * B) * F
      rw [hF_herm.eq]
      simp only [Matrix.mul_assoc]
    rw [h1]
    conv_lhs => rw [hB.spectral_theorem]
    have h1eq : (1 : Mat n) = Unitary.conjStarAlgAut ℂ _ hB.eigenvectorUnitary (Matrix.diagonal fun _ => (1 : ℂ)) := by
      simp [Unitary.conjStarAlgAut_apply]
    conv_lhs => rw [h1eq]
    simp only [F, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hU : (star (hB.eigenvectorUnitary : Mat n)) * (hB.eigenvectorUnitary : Mat n) = 1 :=
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
    have hprod : (hB.eigenvectorUnitary : Mat n) *
        Matrix.diagonal (RCLike.ofReal ∘ hFun δ ∘ hB.eigenvalues) *
        star (hB.eigenvectorUnitary : Mat n) *
        ((hB.eigenvectorUnitary : Mat n) *
          Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) *
          star (hB.eigenvectorUnitary : Mat n)) *
        ((hB.eigenvectorUnitary : Mat n) *
          Matrix.diagonal (RCLike.ofReal ∘ hFun δ ∘ hB.eigenvalues) *
          star (hB.eigenvectorUnitary : Mat n)) =
        (hB.eigenvectorUnitary : Mat n) *
          Matrix.diagonal (fun i => ((hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 : ℝ) : ℂ)) *
          star (hB.eigenvectorUnitary : Mat n) := by
      simp only [Matrix.mul_assoc]
      congr 1
      simp only [← Matrix.mul_assoc]
      have : Matrix.diagonal (RCLike.ofReal ∘ hFun δ ∘ hB.eigenvalues) *
          star (hB.eigenvectorUnitary : Mat n) * (hB.eigenvectorUnitary : Mat n) =
          Matrix.diagonal (RCLike.ofReal ∘ hFun δ ∘ hB.eigenvalues) := by
        rw [Matrix.mul_assoc, hU, mul_one]
      rw [this, Matrix.diagonal_mul_diagonal]
      have : Matrix.diagonal (fun i => (RCLike.ofReal ∘ hFun δ ∘ hB.eigenvalues) i * (RCLike.ofReal ∘ hB.eigenvalues) i) *
          star (hB.eigenvectorUnitary : Mat n) * (hB.eigenvectorUnitary : Mat n) =
          Matrix.diagonal (fun i => (RCLike.ofReal ∘ hFun δ ∘ hB.eigenvalues) i * (RCLike.ofReal ∘ hB.eigenvalues) i) := by
        rw [Matrix.mul_assoc, hU, mul_one]
      rw [this, Matrix.diagonal_mul_diagonal]
      congr 2; funext i; simp [Function.comp_apply]; ring
    rw [hprod, ← sub_mul, ← mul_sub]
    congr 2; ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [hdiff, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    frobenius_norm_mul_unitary_right _ (star hB.eigenvectorUnitary),
    frobenius_norm_mul_unitary_left hB.eigenvectorUnitary, Matrix.frobenius_norm_diagonal]
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc ∑ i : Fin (n + 1), (hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 - 1) ^ 2
      ≤ ∑ i : Fin (n + 1), if hB.eigenvalues i < δ ^ 2 then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hlam0 : 0 ≤ hB.eigenvalues i := by
          have h1 := norm_sq_toEuclideanLin_eq_inner B (hB.eigenvectorBasis i)
          have h2 : (Bᴴ * B).toEuclideanLin (hB.eigenvectorBasis i) =
              (hB.eigenvalues i : ℂ) • hB.eigenvectorBasis i := by
            ext r; simpa [Matrix.toLpLin_apply] using congr_fun (hB.mulVec_eigenvectorBasis i) r
          rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hB.eigenvectorBasis.orthonormal.1 i] at h1
          have hre := congr_arg Complex.re h1
          simpa using (sq_nonneg ‖B.toEuclideanLin (hB.eigenvectorBasis i)‖).trans_eq hre
        split_ifs with hlt
        · have hge0 : 0 ≤ hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 :=
            mul_nonneg hlam0 (sq_nonneg _)
          have hle1 : hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 ≤ 1 := by
            unfold hFun; rw [max_eq_left hlam0, one_div, inv_pow, ← div_eq_mul_inv,
              div_le_one (sq_pos_of_pos (lt_of_lt_of_le hδ (le_max_left _ _)))]
            have hle : Real.sqrt (hB.eigenvalues i) ≤ max δ (Real.sqrt (hB.eigenvalues i)) := le_max_right _ _
            nlinarith [Real.sq_sqrt hlam0, Real.sqrt_nonneg (hB.eigenvalues i)]
          nlinarith
        · push Not at hlt
          have hsqrt : δ ≤ Real.sqrt (hB.eigenvalues i) := by
            rw [← Real.sqrt_sq hδ.le]; exact Real.sqrt_le_sqrt hlt
          have hval : hB.eigenvalues i * hFun δ (hB.eigenvalues i) ^ 2 = 1 := by
            unfold hFun
            rw [max_eq_left hlam0, max_eq_right hsqrt, one_div, inv_pow, Real.sq_sqrt hlam0]
            have hne : hB.eigenvalues i ≠ 0 := by nlinarith
            exact mul_inv_cancel₀ hne
          rw [hval]; norm_num
    _ = ((Finset.univ.filter fun i : Fin (n + 1) => hB.eigenvalues i < δ ^ 2).card : ℝ) := by
        simp [Finset.sum_boole]

lemma phiMap_sub_phiMap_le {n : ℕ} {δ α : ℝ} (hδ : 0 < δ) (hδα : δ ≤ α) (B : Mat n) :
    let hB := Matrix.isHermitian_conjTranspose_mul_self B
    ‖phiMap δ B - phiMap α B‖ ^ 2 ≤
      ((Finset.univ.filter fun i : Fin (n + 1) => hB.eigenvalues i < α ^ 2).card : ℝ) := by
  intro hB
  have hα : 0 < α := lt_of_lt_of_le hδ hδα
  let Dmat : Mat n := hB.cfc (fun t => hFun δ t - hFun α t)
  have hsub : phiMap δ B - phiMap α B = B * Dmat := by
    simp only [phiMap, Dmat, ← mul_sub, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    congr 1
    rw [← sub_mul, ← mul_sub]
    congr 2; ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> simp
  have hD_herm : Dmat.IsHermitian := cfc_isHermitian hB _
  have hsq : ‖phiMap δ B - phiMap α B‖ ^ 2 =
      ∑ i : Fin (n + 1), hB.eigenvalues i * (hFun δ (hB.eigenvalues i) - hFun α (hB.eigenvalues i)) ^ 2 := by
    apply Complex.ofReal_injective
    rw [frobenius_norm_sq_eq_trace, hsub, Matrix.conjTranspose_mul, hD_herm.eq]
    have hprod : Dmat * Bᴴ * (B * Dmat) =
        Unitary.conjStarAlgAut ℂ _ hB.eigenvectorUnitary
          (Matrix.diagonal fun i => ((hB.eigenvalues i * (hFun δ (hB.eigenvalues i) - hFun α (hB.eigenvalues i)) ^ 2 : ℝ) : ℂ)) := by
      have h1 : Dmat * Bᴴ * (B * Dmat) = Dmat * (Bᴴ * B) * Dmat := by simp [Matrix.mul_assoc]
      rw [h1]
      conv_lhs => rw [hB.spectral_theorem]
      simp only [Dmat, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
      have hU : (star (hB.eigenvectorUnitary : Mat n)) * (hB.eigenvectorUnitary : Mat n) = 1 :=
        Unitary.coe_star_mul_self hB.eigenvectorUnitary
      congr 1
      simp only [← Matrix.mul_assoc]
      have hstep1 : Matrix.diagonal (RCLike.ofReal ∘ (fun t => hFun δ t - hFun α t) ∘ hB.eigenvalues) *
          star (hB.eigenvectorUnitary : Mat n) * (hB.eigenvectorUnitary : Mat n) =
          Matrix.diagonal (RCLike.ofReal ∘ (fun t => hFun δ t - hFun α t) ∘ hB.eigenvalues) := by
        rw [Matrix.mul_assoc, hU, mul_one]
      rw [hstep1, Matrix.diagonal_mul_diagonal]
      have hstep2 : Matrix.diagonal (fun i => (RCLike.ofReal ∘ (fun t => hFun δ t - hFun α t) ∘ hB.eigenvalues) i *
          (RCLike.ofReal ∘ hB.eigenvalues) i) *
          star (hB.eigenvectorUnitary : Mat n) * (hB.eigenvectorUnitary : Mat n) =
          Matrix.diagonal (fun i => (RCLike.ofReal ∘ (fun t => hFun δ t - hFun α t) ∘ hB.eigenvalues) i *
          (RCLike.ofReal ∘ hB.eigenvalues) i) := by
        rw [Matrix.mul_assoc, hU, mul_one]
      rw [hstep2, Matrix.diagonal_mul_diagonal]
      congr 2; funext i; simp [Function.comp_apply]; ring
    rw [hprod, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
      Matrix.trace_diagonal, Complex.ofReal_sum]
  rw [hsq]
  calc ∑ i : Fin (n + 1), hB.eigenvalues i * (hFun δ (hB.eigenvalues i) - hFun α (hB.eigenvalues i)) ^ 2
      ≤ ∑ i : Fin (n + 1), if hB.eigenvalues i < α ^ 2 then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hlam0 : 0 ≤ hB.eigenvalues i := by
          have h1 := norm_sq_toEuclideanLin_eq_inner B (hB.eigenvectorBasis i)
          have h2 : (Bᴴ * B).toEuclideanLin (hB.eigenvectorBasis i) =
              (hB.eigenvalues i : ℂ) • hB.eigenvectorBasis i := by
            ext r; simpa [Matrix.toLpLin_apply] using congr_fun (hB.mulVec_eigenvectorBasis i) r
          rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hB.eigenvectorBasis.orthonormal.1 i] at h1
          have hre := congr_arg Complex.re h1
          simpa using (sq_nonneg ‖B.toEuclideanLin (hB.eigenvectorBasis i)‖).trans_eq hre
        split_ifs with hlt
        · have h1 : 0 ≤ Real.sqrt (hB.eigenvalues i) * hFun α (hB.eigenvalues i) :=
            mul_nonneg (Real.sqrt_nonneg _) (hFun_nonneg hα _)
          have h2 : Real.sqrt (hB.eigenvalues i) * hFun α (hB.eigenvalues i) ≤
              Real.sqrt (hB.eigenvalues i) * hFun δ (hB.eigenvalues i) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            unfold hFun
            exact one_div_le_one_div_of_le (lt_of_lt_of_le hδ (le_max_left _ _)) (max_le_max_right _ hδα)
          have h3 : Real.sqrt (hB.eigenvalues i) * hFun δ (hB.eigenvalues i) ≤ 1 := by
            unfold hFun
            rw [max_eq_left hlam0, mul_one_div,
              div_le_one (lt_of_lt_of_le hδ (le_max_left _ _))]
            exact le_max_right _ _
          have heq : hB.eigenvalues i * (hFun δ (hB.eigenvalues i) - hFun α (hB.eigenvalues i)) ^ 2 =
              (Real.sqrt (hB.eigenvalues i) * hFun δ (hB.eigenvalues i) -
                Real.sqrt (hB.eigenvalues i) * hFun α (hB.eigenvalues i)) ^ 2 := by
            have := Real.sq_sqrt hlam0
            nlinarith
          rw [heq]; nlinarith
        · push Not at hlt
          have hsqrtα : α ≤ Real.sqrt (hB.eigenvalues i) := by
            rw [← Real.sqrt_sq hα.le]; exact Real.sqrt_le_sqrt hlt
          have hsqrtδ : δ ≤ Real.sqrt (hB.eigenvalues i) := hδα.trans hsqrtα
          have heq : hFun δ (hB.eigenvalues i) = hFun α (hB.eigenvalues i) := by
            unfold hFun; rw [max_eq_left hlam0, max_eq_right hsqrtδ, max_eq_right hsqrtα]
          rw [heq]; norm_num
    _ = ((Finset.univ.filter fun i : Fin (n + 1) => hB.eigenvalues i < α ^ 2).card : ℝ) := by
        simp [Finset.sum_boole]

lemma phiMap_sub_self_le {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (B : Mat n)
    (hB_cont : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖B.toEuclideanLin v‖ ≤ ‖v‖) :
    ‖phiMap δ B - B‖ ≤ ‖Bᴴ * B - 1‖ := by
  have hB : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have h1 : B = phiMap 1 B := (phiMap_one_eq_self B hB_cont).symm
  have hsq : ‖phiMap δ B - B‖ ^ 2 ≤ ‖Bᴴ * B - 1‖ ^ 2 := by
    let Dmat : Mat n := hB.cfc (fun t => hFun δ t - 1)
    have hsub : phiMap δ B - B = B * Dmat := by
      have h1eq : (1 : Mat n) = hB.cfc (fun _ => 1) := by
        simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
        have hdiag : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => (1 : ℝ)) ∘ hB.eigenvalues) = (1 : Mat n) := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hdiag, mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self]
      calc phiMap δ B - B = B * hB.cfc (hFun δ) - B * 1 := by rw [phiMap, mul_one]
        _ = B * (hB.cfc (hFun δ) - 1) := (mul_sub B _ _).symm
        _ = B * Dmat := by
            congr 1
            rw [h1eq]
            simp only [Dmat, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← sub_mul, ← mul_sub]
            congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
    have hD_herm : Dmat.IsHermitian := cfc_isHermitian hB _
    have hnorm1 : ‖phiMap δ B - B‖ ^ 2 =
        ∑ i : Fin (n + 1), hB.eigenvalues i * (hFun δ (hB.eigenvalues i) - 1) ^ 2 := by
      apply Complex.ofReal_injective
      rw [frobenius_norm_sq_eq_trace, hsub, Matrix.conjTranspose_mul, hD_herm.eq]
      have hprod : Dmat * Bᴴ * (B * Dmat) =
          Unitary.conjStarAlgAut ℂ _ hB.eigenvectorUnitary
            (Matrix.diagonal fun i => ((hB.eigenvalues i * (hFun δ (hB.eigenvalues i) - 1) ^ 2 : ℝ) : ℂ)) := by
        have h1' : Dmat * Bᴴ * (B * Dmat) = Dmat * (Bᴴ * B) * Dmat := by simp [Matrix.mul_assoc]
        rw [h1']
        conv_lhs => rw [hB.spectral_theorem]
        simp only [Dmat, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
        have hU : (star (hB.eigenvectorUnitary : Mat n)) * (hB.eigenvectorUnitary : Mat n) = 1 :=
          Unitary.coe_star_mul_self hB.eigenvectorUnitary
        congr 1
        simp only [← Matrix.mul_assoc]
        have hstep1 : Matrix.diagonal (RCLike.ofReal ∘ (fun t => hFun δ t - 1) ∘ hB.eigenvalues) *
            star (hB.eigenvectorUnitary : Mat n) * (hB.eigenvectorUnitary : Mat n) =
            Matrix.diagonal (RCLike.ofReal ∘ (fun t => hFun δ t - 1) ∘ hB.eigenvalues) := by
          rw [Matrix.mul_assoc, hU, mul_one]
        rw [hstep1, Matrix.diagonal_mul_diagonal]
        have hstep2 : Matrix.diagonal (fun i => (RCLike.ofReal ∘ (fun t => hFun δ t - 1) ∘ hB.eigenvalues) i *
            (RCLike.ofReal ∘ hB.eigenvalues) i) *
            star (hB.eigenvectorUnitary : Mat n) * (hB.eigenvectorUnitary : Mat n) =
            Matrix.diagonal (fun i => (RCLike.ofReal ∘ (fun t => hFun δ t - 1) ∘ hB.eigenvalues) i *
            (RCLike.ofReal ∘ hB.eigenvalues) i) := by
          rw [Matrix.mul_assoc, hU, mul_one]
        rw [hstep2, Matrix.diagonal_mul_diagonal]
        congr 2; funext i; simp [Function.comp_apply]; ring
      rw [hprod, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
        Matrix.trace_diagonal, Complex.ofReal_sum]
    have hnorm2 : ‖Bᴴ * B - 1‖ ^ 2 = ∑ i : Fin (n + 1), (hB.eigenvalues i - 1) ^ 2 := by
      have hdiff : Bᴴ * B - 1 = Unitary.conjStarAlgAut ℂ _ hB.eigenvectorUnitary
          (Matrix.diagonal fun i => ((hB.eigenvalues i - 1 : ℝ) : ℂ)) := by
        conv_lhs => rw [hB.spectral_theorem]
        have h1eq : (1 : Mat n) = Unitary.conjStarAlgAut ℂ _ hB.eigenvectorUnitary (Matrix.diagonal fun _ => (1 : ℂ)) := by
          simp [Unitary.conjStarAlgAut_apply]
        conv_lhs => rw [h1eq]
        simp only [Unitary.conjStarAlgAut_apply, ← sub_mul, ← mul_sub]
        congr 2; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [hdiff, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
        frobenius_norm_mul_unitary_right _ (star hB.eigenvectorUnitary),
        frobenius_norm_mul_unitary_left hB.eigenvectorUnitary, Matrix.frobenius_norm_diagonal,
        PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm1, hnorm2]
    refine Finset.sum_le_sum fun i _ => ?_
    have heig : 0 ≤ hB.eigenvalues i ∧ hB.eigenvalues i ≤ 1 := by
      have h1' := norm_sq_toEuclideanLin_eq_inner B (hB.eigenvectorBasis i)
      have h2' : (Bᴴ * B).toEuclideanLin (hB.eigenvectorBasis i) =
          (hB.eigenvalues i : ℂ) • hB.eigenvectorBasis i := by
        ext r; simpa [Matrix.toLpLin_apply] using congr_fun (hB.mulVec_eigenvectorBasis i) r
      rw [h2', inner_smul_right, inner_self_eq_norm_sq_to_K, hB.eigenvectorBasis.orthonormal.1 i] at h1'
      have hre := congr_arg Complex.re h1'
      rw [Complex.ofReal_re] at hre
      simp at hre
      have hle := hB_cont (hB.eigenvectorBasis i)
      rw [hB.eigenvectorBasis.orthonormal.1 i] at hle
      exact ⟨by nlinarith [norm_nonneg (B.toEuclideanLin (hB.eigenvectorBasis i))],
        by nlinarith [norm_nonneg (B.toEuclideanLin (hB.eigenvectorBasis i))]⟩
    have hsqrt_le : Real.sqrt (hB.eigenvalues i) ≤ 1 := Real.sqrt_le_one.mpr heig.2
    have hval1 : Real.sqrt (hB.eigenvalues i) ≤ Real.sqrt (hB.eigenvalues i) * hFun δ (hB.eigenvalues i) := by
      have hge1 : 1 ≤ hFun δ (hB.eigenvalues i) := by
        unfold hFun; rw [max_eq_left heig.1, one_le_div (lt_of_lt_of_le hδ0 (le_max_left _ _))]
        exact max_le hδ1 hsqrt_le
      nlinarith [Real.sqrt_nonneg (hB.eigenvalues i)]
    have hval2 : Real.sqrt (hB.eigenvalues i) * hFun δ (hB.eigenvalues i) ≤ 1 := by
      unfold hFun; rw [max_eq_left heig.1, mul_one_div,
        div_le_one (lt_of_lt_of_le hδ0 (le_max_left _ _))]
      exact le_max_right _ _
    have heq : hB.eigenvalues i * (hFun δ (hB.eigenvalues i) - 1) ^ 2 =
        (Real.sqrt (hB.eigenvalues i) * hFun δ (hB.eigenvalues i) - Real.sqrt (hB.eigenvalues i)) ^ 2 := by
      have := Real.sq_sqrt heig.1
      nlinarith
    rw [heq]
    have hlam_le_sqrt : hB.eigenvalues i ≤ Real.sqrt (hB.eigenvalues i) := by
      nlinarith [Real.sq_sqrt heig.1, Real.sqrt_nonneg (hB.eigenvalues i)]
    nlinarith
  nlinarith [norm_nonneg (phiMap δ B - B), norm_nonneg (Bᴴ * B - 1)]

lemma phiMap_lipschitz {n : ℕ} {α : ℝ} (hα : 0 < α) (B1 B2 : Mat n)
    (h1 : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖B1.toEuclideanLin v‖ ≤ ‖v‖)
    (h2 : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), ‖B2.toEuclideanLin v‖ ≤ ‖v‖) :
    ‖phiMap α B1 - phiMap α B2‖ ≤ (1 / α + 1 / α ^ 3) * ‖B1 - B2‖ := by
  have hB1 := Matrix.isHermitian_conjTranspose_mul_self B1
  have hB2 := Matrix.isHermitian_conjTranspose_mul_self B2
  have hsplit : phiMap α B1 - phiMap α B2 =
      (B1 - B2) * hB1.cfc (hFun α) + B2 * (hB1.cfc (hFun α) - hB2.cfc (hFun α)) := by
    simp only [phiMap, sub_mul, mul_sub]; abel
  rw [hsplit]
  have hop_cfc : ∀ v : EuclideanSpace ℂ (Fin (n + 1)),
      ‖(hB1.cfc (hFun α)).toEuclideanLin v‖ ≤ (1 / α) * ‖v‖ := by
    intro v
    have hsq : ‖(hB1.cfc (hFun α)).toEuclideanLin v‖ ^ 2 ≤ ((1 / α) * ‖v‖) ^ 2 := by
      have hF_herm : (hB1.cfc (hFun α)).IsHermitian := by
        simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.IsHermitian,
          Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
        have hdiag : star (RCLike.ofReal ∘ hFun α ∘ hB1.eigenvalues : Fin (n + 1) → ℂ) =
            RCLike.ofReal ∘ hFun α ∘ hB1.eigenvalues := by
          funext i; simp [Pi.star_apply, Function.comp_apply]
        rw [hdiag]
        simp [Matrix.star_eq_conjTranspose]
      have hsq_eq : (hB1.cfc (hFun α))ᴴ * (hB1.cfc (hFun α)) =
          Unitary.conjStarAlgAut ℂ _ hB1.eigenvectorUnitary
            (Matrix.diagonal fun i => ((hFun α (hB1.eigenvalues i) ^ 2 : ℝ) : ℂ)) := by
        rw [hF_herm.eq]
        simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
        have hU : (star (hB1.eigenvectorUnitary : Mat n)) * (hB1.eigenvectorUnitary : Mat n) = 1 :=
          Unitary.coe_star_mul_self hB1.eigenvectorUnitary
        congr 1; simp only [← Matrix.mul_assoc]
        have : Matrix.diagonal (RCLike.ofReal ∘ hFun α ∘ hB1.eigenvalues) *
            star (hB1.eigenvectorUnitary : Mat n) * (hB1.eigenvectorUnitary : Mat n) =
            Matrix.diagonal (RCLike.ofReal ∘ hFun α ∘ hB1.eigenvalues) := by
          rw [Matrix.mul_assoc, hU, mul_one]
        rw [this, Matrix.diagonal_mul_diagonal]
        congr 2; funext i; simp [Function.comp_apply]; ring
      have hre := congr_arg Complex.re (norm_sq_toEuclideanLin_eq_inner (hB1.cfc (hFun α)) v)
      simp only [Complex.ofReal_re] at hre
      rw [hre, hsq_eq]
      let w : EuclideanSpace ℂ (Fin (n + 1)) :=
        ((star (hB1.eigenvectorUnitary : Mat n))).toEuclideanLin v
      have hw_norm : ‖w‖ = ‖v‖ := by
        have hU := isContraction_unitary (star hB1.eigenvectorUnitary) v
        have hU' := isContraction_unitary hB1.eigenvectorUnitary w
        have hvw : (hB1.eigenvectorUnitary : Mat n).toEuclideanLin w = v := by
          ext r; simp only [w, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
          rw [← Unitary.coe_star, Unitary.coe_mul_star_self hB1.eigenvectorUnitary, Matrix.one_mulVec]
        rw [hvw] at hU'; exact le_antisymm hU hU'
      have hinner_eq : inner ℂ v ((Unitary.conjStarAlgAut ℂ _ hB1.eigenvectorUnitary
          (Matrix.diagonal fun i => ((hFun α (hB1.eigenvalues i) ^ 2 : ℝ) : ℂ))).toEuclideanLin v) =
          ∑ i : Fin (n + 1), ((hFun α (hB1.eigenvalues i) ^ 2 : ℝ) : ℂ) * (‖w i‖ ^ 2 : ℂ) := by
        simp only [Unitary.conjStarAlgAut_apply]
        have hlin : ((hB1.eigenvectorUnitary : Mat n) *
            Matrix.diagonal (fun i => ((hFun α (hB1.eigenvalues i) ^ 2 : ℝ) : ℂ)) *
            star (hB1.eigenvectorUnitary : Mat n)).toEuclideanLin v =
            (hB1.eigenvectorUnitary : Mat n).toEuclideanLin
              ((Matrix.diagonal (fun i => ((hFun α (hB1.eigenvalues i) ^ 2 : ℝ) : ℂ))).toEuclideanLin w) := by
          ext r; simp [w, toEuclideanLin_apply_eq, Matrix.mulVec_mulVec]
        rw [hlin]
        have hadj : inner ℂ v ((hB1.eigenvectorUnitary : Mat n).toEuclideanLin
            ((Matrix.diagonal (fun i => ((hFun α (hB1.eigenvalues i) ^ 2 : ℝ) : ℂ))).toEuclideanLin w)) =
            inner ℂ w ((Matrix.diagonal (fun i => ((hFun α (hB1.eigenvalues i) ^ 2 : ℝ) : ℂ))).toEuclideanLin w) :=
          inner_toEuclideanLin_left (hB1.eigenvectorUnitary : Mat n) v _
        rw [hadj]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          toEuclideanLin_apply_eq, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hconj : w.ofLp i * (starRingEnd ℂ) (w.ofLp i) = (‖w i‖ ^ 2 : ℂ) := by
          rw [Complex.mul_conj']
        simp only [Pi.star_apply, Complex.star_def]
        calc (((hFun α (hB1.eigenvalues i) ^ 2 : ℝ) : ℂ) * w.ofLp i) * (starRingEnd ℂ) (w.ofLp i)
            = ((hFun α (hB1.eigenvalues i) ^ 2 : ℝ) : ℂ) * (w.ofLp i * (starRingEnd ℂ) (w.ofLp i)) := by ring
          _ = _ := by rw [hconj]
      rw [hinner_eq, Complex.re_sum, mul_pow]
      calc ∑ i : Fin (n + 1), (((hFun α (hB1.eigenvalues i) ^ 2 : ℝ) : ℂ) * (‖w i‖ ^ 2 : ℂ)).re
          = ∑ i : Fin (n + 1), hFun α (hB1.eigenvalues i) ^ 2 * ‖w i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [show (‖w i‖ ^ 2 : ℂ) = ((‖w i‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
              ← Complex.ofReal_mul, Complex.ofReal_re]
        _ ≤ ∑ i : Fin (n + 1), (1 / α) ^ 2 * ‖w i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have h0 := hFun_nonneg hα (hB1.eigenvalues i)
            have hle := hFun_le_inv hα (hB1.eigenvalues i)
            nlinarith
        _ = (1 / α) ^ 2 * ‖w‖ ^ 2 := by rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
        _ = (1 / α) ^ 2 * ‖v‖ ^ 2 := by rw [hw_norm]
    nlinarith [norm_nonneg ((hB1.cfc (hFun α)).toEuclideanLin v),
      mul_nonneg (div_nonneg zero_le_one hα.le) (norm_nonneg v)]
  have hterm1 : ‖(B1 - B2) * hB1.cfc (hFun α)‖ ≤ ‖B1 - B2‖ * (1 / α) :=
    frobenius_norm_mul_le_op_right (B1 - B2) (hB1.cfc (hFun α)) (1 / α) (by positivity) hop_cfc
  have hterm2 : ‖B2 * (hB1.cfc (hFun α) - hB2.cfc (hFun α))‖ ≤
      1 * ‖hB1.cfc (hFun α) - hB2.cfc (hFun α)‖ :=
    frobenius_norm_mul_le_op_left B2 _ 1 zero_le_one (fun v => by simpa using h2 v)
  have hlip : ‖hB1.cfc (hFun α) - hB2.cfc (hFun α)‖ ≤ (1 / (2 * α ^ 3)) * ‖B1ᴴ * B1 - B2ᴴ * B2‖ :=
    cfc_lipschitz_frobenius (B1ᴴ * B1) (B2ᴴ * B2) hB1 hB2 (hFun α) (1 / (2 * α ^ 3))
      (by positivity) (hFun_lipschitz hα)
  have hdef : ‖B1ᴴ * B1 - B2ᴴ * B2‖ ≤ 2 * ‖B1 - B2‖ := defect_sub_le B1 B2 h1 h2
  have h2' : ‖B2 * (hB1.cfc (hFun α) - hB2.cfc (hFun α))‖ ≤ (1 / α ^ 3) * ‖B1 - B2‖ := by
    calc ‖B2 * (hB1.cfc (hFun α) - hB2.cfc (hFun α))‖
        ≤ 1 * ‖hB1.cfc (hFun α) - hB2.cfc (hFun α)‖ := hterm2
      _ = ‖hB1.cfc (hFun α) - hB2.cfc (hFun α)‖ := one_mul _
      _ ≤ (1 / (2 * α ^ 3)) * ‖B1ᴴ * B1 - B2ᴴ * B2‖ := hlip
      _ ≤ (1 / (2 * α ^ 3)) * (2 * ‖B1 - B2‖) := mul_le_mul_of_nonneg_left hdef (by positivity)
      _ = (1 / α ^ 3) * ‖B1 - B2‖ := by ring
  calc ‖(B1 - B2) * hB1.cfc (hFun α) + B2 * (hB1.cfc (hFun α) - hB2.cfc (hFun α))‖
      ≤ ‖(B1 - B2) * hB1.cfc (hFun α)‖ + ‖B2 * (hB1.cfc (hFun α) - hB2.cfc (hFun α))‖ := norm_add_le _ _
    _ ≤ ‖B1 - B2‖ * (1 / α) + (1 / α ^ 3) * ‖B1 - B2‖ := add_le_add hterm1 h2'
    _ = (1 / α + 1 / α ^ 3) * ‖B1 - B2‖ := by ring

end FunctionalCalculus

section MasterLemma

noncomputable def mkSeq (A : ∀ n : ℕ, Mat n)
    (hA : ∀ n v, ‖(A n).toEuclideanLin v‖ ≤ ‖v‖) : MatrixSequences :=
  ⟨fun n => (1 / Real.sqrt ((n : ℝ) + 1)) • A n, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    exact (div_le_one (sqrt_n_pos n)).mpr (frobenius_norm_le_sqrt_of_contraction (A n) (hA n))⟩

lemma matrixAt_mkSeq (A : ∀ n : ℕ, Mat n)
    (hA : ∀ n v, ‖(A n).toEuclideanLin v‖ ≤ ‖v‖) (n : ℕ) :
    matrixAt (mkSeq A hA) n = A n := by
  change Real.sqrt ((n : ℝ) + 1) • ((1 / Real.sqrt ((n : ℝ) + 1)) • A n) = A n
  rw [smul_smul, mul_one_div_cancel (sqrt_n_pos n).ne', one_smul]

lemma mkSeq_norm_sub_le (A B : ∀ n : ℕ, Mat n)
    (hA : ∀ n v, ‖(A n).toEuclideanLin v‖ ≤ ‖v‖)
    (hB : ∀ n v, ‖(B n).toEuclideanLin v‖ ≤ ‖v‖)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, ‖A n - B n‖ / Real.sqrt ((n : ℝ) + 1) ≤ C) :
    ‖mkSeq A hA - mkSeq B hB‖ ≤ C := by
  refine lp.norm_le_of_forall_le hC fun n => ?_
  have hsub : (mkSeq A hA - mkSeq B hB) n = (1 / Real.sqrt ((n : ℝ) + 1)) • (A n - B n) := by
    change (1 / Real.sqrt ((n : ℝ) + 1)) • A n - (1 / Real.sqrt ((n : ℝ) + 1)) • B n = _
    rw [smul_sub]
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
  exact hbound n

lemma uniform_defect_tendsto_zero {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, ApproximatelyUnitarySequences)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y : K,
      ‖(matrixAt (f y).1 n)ᴴ * matrixAt (f y).1 n - 1‖ / Real.sqrt ((n : ℝ) + 1) < ε := by
  classical
  intro ε hε
  let U : K → Set K := fun y0 => {y : K | ‖(f y).1 - (f y0).1‖ < ε / 4}
  have hopen : ∀ y0, IsOpen (U y0) := fun y0 =>
    isOpen_lt ((continuous_subtype_val.comp f.continuous).sub continuous_const).norm continuous_const
  have hcov : (Set.univ : Set K) ⊆ ⋃ y0 : K, U y0 := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, by simp [U, hε]⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hopen hcov
  have hN_each : ∀ y0 ∈ s, ∃ N0 : ℕ, ∀ n ≥ N0,
      ‖(matrixAt (f y0).1 n)ᴴ * matrixAt (f y0).1 n - 1‖ / Real.sqrt ((n : ℝ) + 1) < ε / 2 := by
    intro y0 _
    have htend := (f y0).2.2.1
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N0, hN0⟩ := htend (ε / 2) (by linarith)
    refine ⟨N0, fun n hn => ?_⟩
    have h := hN0 n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (sqrt_n_pos n).le)] at h
    exact h
  choose N_fn hN_fn using hN_each
  refine ⟨s.sup fun y0 => if h : y0 ∈ s then N_fn y0 h else 0, fun n hn y => ?_⟩
  have hy_mem : y ∈ ⋃ y0 ∈ s, U y0 := hs (Set.mem_univ y)
  simp only [Set.mem_iUnion] at hy_mem
  obtain ⟨y0, hy0s, hyU⟩ := hy_mem
  have hn0 : N_fn y0 hy0s ≤ n := by
    have hle : (if h : y0 ∈ s then N_fn y0 h else 0) ≤
        s.sup fun y0 => if h : y0 ∈ s then N_fn y0 h else 0 :=
      Finset.le_sup (f := fun y0 => if h : y0 ∈ s then N_fn y0 h else 0) hy0s
    simp only [hy0s, ↓reduceDIte] at hle
    omega
  have hdef0 := hN_fn y0 hy0s n hn0
  have hdiff : ‖(matrixAt (f y).1 n)ᴴ * matrixAt (f y).1 n - (matrixAt (f y0).1 n)ᴴ * matrixAt (f y0).1 n‖ /
      Real.sqrt ((n : ℝ) + 1) ≤ 2 * ‖(f y).1 - (f y0).1‖ := by
    calc ‖(matrixAt (f y).1 n)ᴴ * matrixAt (f y).1 n - (matrixAt (f y0).1 n)ᴴ * matrixAt (f y0).1 n‖ /
          Real.sqrt ((n : ℝ) + 1)
        ≤ (2 * ‖matrixAt (f y).1 n - matrixAt (f y0).1 n‖) / Real.sqrt ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right (defect_sub_le _ _ ((f y).2.1 n) ((f y0).2.1 n)) (sqrt_n_pos n).le
      _ = 2 * (‖matrixAt (f y).1 n - matrixAt (f y0).1 n‖ / Real.sqrt ((n : ℝ) + 1)) := by ring
      _ ≤ 2 * ‖(f y).1 - (f y0).1‖ :=
          mul_le_mul_of_nonneg_left (norm_matrixAt_sub_div_le (f y).1 (f y0).1 n) (by norm_num)
  have htri : ‖(matrixAt (f y).1 n)ᴴ * matrixAt (f y).1 n - 1‖ ≤
      ‖(matrixAt (f y).1 n)ᴴ * matrixAt (f y).1 n - (matrixAt (f y0).1 n)ᴴ * matrixAt (f y0).1 n‖ +
      ‖(matrixAt (f y0).1 n)ᴴ * matrixAt (f y0).1 n - 1‖ := by
    have := norm_add_le
      ((matrixAt (f y).1 n)ᴴ * matrixAt (f y).1 n - (matrixAt (f y0).1 n)ᴴ * matrixAt (f y0).1 n)
      ((matrixAt (f y0).1 n)ᴴ * matrixAt (f y0).1 n - 1)
    simpa [sub_add_sub_cancel] using this
  have htri_div := div_le_div_of_nonneg_right htri (sqrt_n_pos n).le
  rw [add_div] at htri_div
  linarith [show ‖(f y).1 - (f y0).1‖ < ε / 4 from hyU]

lemma exists_finite_net {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, ApproximatelyUnitarySequences)) (η : ℝ) (hη : 0 < η) :
    ∃ (M : ℕ) (pts : Fin M → K), ∀ y : K, ∃ j : Fin M, ‖(f y).1 - (f (pts j)).1‖ < η := by
  let U : K → Set K := fun y0 => {y : K | ‖(f y).1 - (f y0).1‖ < η}
  have hopen : ∀ y0, IsOpen (U y0) := fun y0 =>
    isOpen_lt ((continuous_subtype_val.comp f.continuous).sub continuous_const).norm continuous_const
  have hcov : (Set.univ : Set K) ⊆ ⋃ y0 : K, U y0 := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, by simp [U, hη]⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hopen hcov
  refine ⟨s.card, fun j => (s.equivFin.symm j).1, fun y => ?_⟩
  have hy := hs (Set.mem_univ y)
  simp only [Set.mem_iUnion] at hy
  obtain ⟨y0, hy0s, hyU⟩ := hy
  refine ⟨s.equivFin ⟨y0, hy0s⟩, ?_⟩
  simpa [U] using hyU

def levelOfFn (T : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range (n + 2)).sup fun m => if T m ≤ n then m else 0

lemma levelOfFn_ge (T : ℕ → ℕ) (m n : ℕ) (hm_lt : m < n + 2) (hmn : T m ≤ n) :
    m ≤ levelOfFn T n := by
  have hle := Finset.le_sup (f := fun k => if T k ≤ n then k else 0) (Finset.mem_range.mpr hm_lt)
  simpa [levelOfFn, hmn] using hle

lemma finset_sup_zero_or_le (T : ℕ → ℕ) (n : ℕ) (s : Finset ℕ) :
    (s.sup fun m => if T m ≤ n then m else 0) = 0 ∨
      T (s.sup fun m => if T m ≤ n then m else 0) ≤ n := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    rcases ih with h0 | hle
    · rw [h0, Nat.max_zero]
      split_ifs with h
      · right; exact h
      · left; rfl
    · split_ifs with h
      · right
        rcases le_total a (s.sup fun m => if T m ≤ n then m else 0) with h1 | h1
        · rw [sup_eq_right.mpr h1]; exact hle
        · rw [sup_eq_left.mpr h1]; exact h
      · right; simpa using hle

set_option maxHeartbeats 800000 in
lemma trace_one_sub_H_pow_le {n L : ℕ} (hL : 0 < L)
    (U D : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (τ : ℝ) (hτ : 0 ≤ τ)
    (htr : ∀ r : ℕ, 1 ≤ r → r ≤ L →
      ‖(((U : Mat n)ᴴ * (D : Mat n)) ^ r).trace‖ / ((n : ℝ) + 1) ≤ τ) :
    let H : Mat n := ((1 / 4 : ℝ) : ℂ) • (((U : Mat n) + (D : Mat n))ᴴ * ((U : Mat n) + (D : Mat n)))
    (((1 - H) ^ L).trace).re / ((n : ℝ) + 1) ≤
      1 / Real.sqrt (2 * (L : ℝ) + 1) + τ := by
  intro H
  have hUs : (U : Mat n)ᴴ * (U : Mat n) = 1 := Unitary.coe_star_mul_self U
  have hUm : (U : Mat n) * (U : Mat n)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hDs : (D : Mat n)ᴴ * (D : Mat n) = 1 := Unitary.coe_star_mul_self D
  have hDm : (D : Mat n) * (D : Mat n)ᴴ = 1 := Unitary.coe_mul_star_self D
  let V : Mat n := (U : Mat n)ᴴ * (D : Mat n)
  have hV_unit : Vᴴ * V = 1 ∧ V * Vᴴ = 1 := by
    have h1 : Vᴴ * V = 1 := by
      calc Vᴴ * V = (D : Mat n)ᴴ * ((U : Mat n) * (U : Mat n)ᴴ) * (D : Mat n) := by
            simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (D : Mat n)ᴴ * (D : Mat n) := by rw [hUm, mul_one]
        _ = 1 := hDs
    have h2 : V * Vᴴ = 1 := by
      calc V * Vᴴ = (U : Mat n)ᴴ * ((D : Mat n) * (D : Mat n)ᴴ) * (U : Mat n) := by
            simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (U : Mat n)ᴴ * (U : Mat n) := by rw [hDm, mul_one]
        _ = 1 := hUs
    exact ⟨h1, h2⟩
  have hH_eq : 1 - H = ((1 / 4 : ℝ) : ℂ) • (2 • (1 : Mat n) - V - Vᴴ) := by
    simp only [H, V, Matrix.conjTranspose_add, add_mul, mul_add, hUs, hDs,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, two_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hcomm : Commute V Vᴴ := by
    rw [Commute, SemiconjBy, hV_unit.1, hV_unit.2]
  have hstep : 2 • (1 : Mat n) - V - Vᴴ = -Vᴴ * (1 - V) ^ 2 := by
    have h1 : Vᴴ * (V * V) = V := by rw [← Matrix.mul_assoc, hV_unit.1, one_mul]
    calc 2 • (1 : Mat n) - V - Vᴴ
        = -(Vᴴ - 2 • (1 : Mat n) + V) := by abel
      _ = -(Vᴴ * 1 - Vᴴ * V - Vᴴ * V + Vᴴ * (V * V)) := by
          rw [mul_one, hV_unit.1, h1, two_smul]; abel
      _ = -Vᴴ * (1 - V) ^ 2 := by
          rw [sq]; noncomm_ring
  have hneg1 : ∀ m : ℕ, (-1 : Mat n) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) • (1 : Mat n) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, Matrix.smul_mul, one_mul, smul_neg, ← neg_smul]
      congr 1; push_cast; ring
  have hpow_eq : (1 - H) ^ L =
      ((1 / (4 : ℝ) ^ L : ℝ) : ℂ) •
        ∑ s ∈ Finset.range (2 * L + 1),
          (((-1 : ℝ) ^ (L + s) * (Nat.choose (2 * L) s : ℝ) : ℝ) : ℂ) •
            (if s ≤ L then Vᴴ ^ (L - s) else V ^ (s - L)) := by
    rw [hH_eq, smul_pow, hstep]
    have hcomm2 : Commute (-Vᴴ) ((1 - V) ^ 2) := by
      have h1 : Commute Vᴴ (1 - V) := (Commute.one_right Vᴴ).sub_right hcomm.symm
      exact (h1.neg_left).pow_right 2
    rw [hcomm2.mul_pow, ← pow_mul, neg_pow, hneg1 L, Matrix.smul_mul, one_mul]
    have hbin : (1 - V) ^ (2 * L) =
        ∑ s ∈ Finset.range (2 * L + 1),
          (((-1 : ℝ) ^ s * (Nat.choose (2 * L) s : ℝ) : ℝ) : ℂ) • V ^ s := by
      have h := (Commute.one_right (-V)).add_pow (2 * L)
      rw [show -V + 1 = 1 - V by abel] at h
      rw [h]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [one_pow, mul_one, neg_pow, hneg1 s, Matrix.smul_mul, one_mul,
        ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1; push_cast; ring
    rw [hbin, Matrix.smul_mul, Finset.mul_sum, Finset.smul_sum]
    have hsmul1 : (((1 / 4 : ℝ) : ℂ) ^ L) = ((1 / (4 : ℝ) ^ L : ℝ) : ℂ) := by
      push_cast; simp [one_div]
    rw [hsmul1]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_le : s ≤ 2 * L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hcancel : Vᴴ ^ L * V ^ s = if s ≤ L then Vᴴ ^ (L - s) else V ^ (s - L) := by
      split_ifs with hle
      · have : L = (L - s) + s := (Nat.sub_add_cancel hle).symm
        conv_lhs => rw [this]
        rw [pow_add, Matrix.mul_assoc, ← hcomm.symm.mul_pow, hV_unit.1, one_pow, mul_one]
      · have : s = L + (s - L) := (Nat.add_sub_cancel' (le_of_not_ge hle)).symm
        conv_lhs => rw [this]
        rw [pow_add, ← Matrix.mul_assoc, ← hcomm.symm.mul_pow, hV_unit.1, one_pow, one_mul]
    rw [Matrix.mul_smul, hcancel, smul_smul]
    congr 1
    push_cast; rw [pow_add]; ring
  rw [hpow_eq, Matrix.trace_smul, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  have htr_bound : ∀ s ∈ Finset.range (2 * L + 1), s ≠ L →
      ‖(if s ≤ L then Vᴴ ^ (L - s) else V ^ (s - L)).trace‖ / ((n : ℝ) + 1) ≤ τ := by
    intro s hs hne
    have hs_le : s ≤ 2 * L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    split_ifs with hle
    · have h1 : 1 ≤ L - s := by omega
      have h2 : L - s ≤ L := by omega
      have hconj : (Vᴴ ^ (L - s)).trace = (starRingEnd ℂ) ((V ^ (L - s)).trace) := by
        rw [← Matrix.conjTranspose_pow, Matrix.trace_conjTranspose]; rfl
      rw [hconj, Complex.norm_conj]
      exact htr (L - s) h1 h2
    · have h1 : 1 ≤ s - L := by omega
      have h2 : s - L ≤ L := by omega
      exact htr (s - L) h1 h2
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum_split :
      (∑ s ∈ Finset.range (2 * L + 1),
        (-1 : ℝ) ^ (L + s) * (Nat.choose (2 * L) s : ℝ) *
          ((if s ≤ L then Vᴴ ^ (L - s) else V ^ (s - L)).trace).re) / ((n : ℝ) + 1) ≤
      (Nat.choose (2 * L) L : ℝ) + (4 : ℝ) ^ L * τ := by
    rw [Finset.sum_div]
    have hLmem : L ∈ Finset.range (2 * L + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hLmem]
    have hLterm : (-1 : ℝ) ^ (L + L) * (Nat.choose (2 * L) L : ℝ) *
        ((if L ≤ L then Vᴴ ^ (L - L) else V ^ (L - L)).trace).re / ((n : ℝ) + 1) =
        (Nat.choose (2 * L) L : ℝ) := by
      have heven : (-1 : ℝ) ^ (L + L) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, heven, one_mul,
        Matrix.trace_one, Fintype.card_fin]
      rw [show (((n + 1 : ℕ) : ℂ)).re = (n : ℝ) + 1 by simp]
      exact mul_div_cancel_right₀ _ hn1.ne'
    rw [hLterm]
    gcongr
    calc ∑ s ∈ (Finset.range (2 * L + 1)).erase L,
          (-1 : ℝ) ^ (L + s) * (Nat.choose (2 * L) s : ℝ) *
            ((if s ≤ L then Vᴴ ^ (L - s) else V ^ (s - L)).trace).re / ((n : ℝ) + 1)
        ≤ ∑ s ∈ (Finset.range (2 * L + 1)).erase L,
            (Nat.choose (2 * L) s : ℝ) * τ := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hmem := Finset.mem_of_mem_erase hs
          have hne := Finset.ne_of_mem_erase hs
          have h1 : |(-1 : ℝ) ^ (L + s) * (Nat.choose (2 * L) s : ℝ) *
              ((if s ≤ L then Vᴴ ^ (L - s) else V ^ (s - L)).trace).re / ((n : ℝ) + 1)| ≤
              (Nat.choose (2 * L) s : ℝ) * τ := by
            rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hn1, mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hn1.le).trans
              (htr_bound s hmem hne)
          exact (le_abs_self _).trans h1
      _ ≤ ∑ s ∈ Finset.range (2 * L + 1), (Nat.choose (2 * L) s : ℝ) * τ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) hτ)
      _ = (∑ s ∈ Finset.range (2 * L + 1), (Nat.choose (2 * L) s : ℝ)) * τ :=
          (Finset.sum_mul _ _ _).symm
      _ = (4 : ℝ) ^ L * τ := by
          have hsum_bin : ∑ s ∈ Finset.range (2 * L + 1), (Nat.choose (2 * L) s : ℝ) = (2 : ℝ) ^ (2 * L) := by
            exact_mod_cast Nat.sum_range_choose (2 * L)
          rw [hsum_bin, pow_mul]; norm_num
  calc (1 / (4 : ℝ) ^ L * ∑ s ∈ Finset.range (2 * L + 1),
          (-1 : ℝ) ^ (L + s) * (Nat.choose (2 * L) s : ℝ) *
            ((if s ≤ L then Vᴴ ^ (L - s) else V ^ (s - L)).trace).re) / ((n : ℝ) + 1)
      = 1 / (4 : ℝ) ^ L * ((∑ s ∈ Finset.range (2 * L + 1),
          (-1 : ℝ) ^ (L + s) * (Nat.choose (2 * L) s : ℝ) *
            ((if s ≤ L then Vᴴ ^ (L - s) else V ^ (s - L)).trace).re) / ((n : ℝ) + 1)) := by ring
    _ ≤ 1 / (4 : ℝ) ^ L * ((Nat.choose (2 * L) L : ℝ) + (4 : ℝ) ^ L * τ) :=
        mul_le_mul_of_nonneg_left hsum_split (by positivity)
    _ = (Nat.choose (2 * L) L : ℝ) / (4 : ℝ) ^ L + τ := by
        have h4 : (4 : ℝ) ^ L ≠ 0 := by positivity
        field_simp [h4]
    _ ≤ 1 / Real.sqrt (2 * (L : ℝ) + 1) + τ := by
        linarith [centralBinom_div_four_pow_le L]

set_option maxHeartbeats 800000 in
lemma small_sv_count_bound {n L : ℕ} (hL : 0 < L)
    (S : Mat n) (U D : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (r α τ : ℝ) (_hr0 : 0 ≤ r) (_hr1 : r ≤ 1) (hα : 0 < α) (hτ : 0 ≤ τ)
    (h4αL : 4 * α ^ 2 * (L : ℝ) ≤ 1 / 2)
    (htr : ∀ k : ℕ, 1 ≤ k → k ≤ L →
      ‖(((U : Mat n)ᴴ * (D : Mat n)) ^ k).trace‖ / ((n : ℝ) + 1) ≤ τ) :
    let C : Mat n := (1 - r : ℝ) • (U : Mat n) + r • (D : Mat n)
    let hS : (Sᴴ * S).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S
    ((Finset.univ.filter fun i : Fin (n + 1) => hS.eigenvalues i < α ^ 2).card : ℝ) / ((n : ℝ) + 1) ≤
      (‖C - S‖ / Real.sqrt ((n : ℝ) + 1)) ^ 2 / α ^ 2 +
        2 * (1 / Real.sqrt (2 * (L : ℝ) + 1) + τ) := by
  intro C hS
  let v := hS.eigenvectorBasis
  let E := Finset.univ.filter fun i : Fin (n + 1) => hS.eigenvalues i < α ^ 2
  let E1 := E.filter fun i => α ≤ ‖(C - S).toEuclideanLin (v i)‖
  let E2 := E.filter fun i => ‖(C - S).toEuclideanLin (v i)‖ < α
  have hE_card : (E.card : ℝ) = (E1.card : ℝ) + (E2.card : ℝ) := by
    have : E.card = E1.card + E2.card := by
      have hdisj : Disjoint E1 E2 :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1 h2
      have hunion : E1 ∪ E2 = E := by
        ext i
        simp only [E1, E2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hE, _⟩ | ⟨hE, _⟩) <;> exact hE
        · intro hE
          rcases le_or_gt α ‖(C - S).toEuclideanLin (v i)‖ with h1 | h2
          · exact Or.inl ⟨hE, h1⟩
          · exact Or.inr ⟨hE, h2⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast this
  have hE1 : (E1.card : ℝ) / ((n : ℝ) + 1) ≤ (‖C - S‖ / Real.sqrt ((n : ℝ) + 1)) ^ 2 / α ^ 2 := by
    have h1 : α ^ 2 * (E1.card : ℝ) ≤ ‖C - S‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_orthonormalBasis (C - S) v]
      calc α ^ 2 * (E1.card : ℝ)
          = ∑ _i ∈ E1, α ^ 2 := by simp [mul_comm]
        _ ≤ ∑ i ∈ E1, ‖(C - S).toEuclideanLin (v i)‖ ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have := (Finset.mem_filter.mp hi).2
            nlinarith
        _ ≤ ∑ i : Fin (n + 1), ‖(C - S).toEuclideanLin (v i)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_pow, sq_sqrt_n n, div_div, div_le_div_iff₀ hn1 (mul_pos hn1 (sq_pos_of_pos hα))]
    nlinarith
  let H : Mat n := ((1 / 4 : ℝ) : ℂ) • (((U : Mat n) + (D : Mat n))ᴴ * ((U : Mat n) + (D : Mat n)))
  let T : Mat n := 1 - H
  have hT_herm : T.IsHermitian := by
    have hH_herm : H.IsHermitian := by
      rw [Matrix.IsHermitian]
      dsimp only [H]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp
    exact Matrix.isHermitian_one.sub hH_herm
  have hT_eig_nonneg : ∀ i, 0 ≤ hT_herm.eigenvalues i := by
    intro i
    let w := hT_herm.eigenvectorBasis i
    have hw1 : ‖w‖ = 1 := hT_herm.eigenvectorBasis.orthonormal.1 i
    have heig : (hT_herm.eigenvalues i : ℂ) = inner ℂ w (T.toEuclideanLin w) := by
      have h2 : T.toEuclideanLin w = (hT_herm.eigenvalues i : ℂ) • w := by
        ext r; simpa [toEuclideanLin_apply_eq] using congr_fun (hT_herm.mulVec_eigenvectorBasis i) r
      rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hw1]
      simp
    have hre : hT_herm.eigenvalues i = 1 - (1 / 4 : ℝ) * ‖((U : Mat n) + (D : Mat n)).toEuclideanLin w‖ ^ 2 := by
      have h1 : inner ℂ w (T.toEuclideanLin w) =
          (1 : ℂ) - ((1 / 4 : ℝ) : ℂ) * ((‖((U : Mat n) + (D : Mat n)).toEuclideanLin w‖ ^ 2 : ℝ) : ℂ) := by
        have hlin : T.toEuclideanLin w = w - ((1 / 4 : ℝ) : ℂ) •
            (((U : Mat n) + (D : Mat n))ᴴ * ((U : Mat n) + (D : Mat n))).toEuclideanLin w := by
          ext r
          simp only [T, H, toEuclideanLin_apply_eq, Matrix.sub_mulVec, Matrix.one_mulVec,
            Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply]
        rw [hlin, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hw1,
          ← norm_sq_toEuclideanLin_eq_inner]
        simp
      have h2 := congr_arg Complex.re (heig.trans h1)
      rw [Complex.ofReal_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero] at h2
      exact h2
    rw [hre]
    have hnorm : ‖((U : Mat n) + (D : Mat n)).toEuclideanLin w‖ ≤ 2 := by
      have hadd : ((U : Mat n) + (D : Mat n)).toEuclideanLin w =
          (U : Mat n).toEuclideanLin w + (D : Mat n).toEuclideanLin w := by
        ext r; simp [toEuclideanLin_apply_eq]
      rw [hadd]
      have hU := isContraction_unitary U w
      have hD := isContraction_unitary D w
      rw [hw1] at hU hD
      linarith [norm_add_le ((U : Mat n).toEuclideanLin w) ((D : Mat n).toEuclideanLin w)]
    nlinarith [norm_nonneg (((U : Mat n) + (D : Mat n)).toEuclideanLin w)]
  have hCH : ∀ w : EuclideanSpace ℂ (Fin (n + 1)),
      (inner ℂ w (H.toEuclideanLin w)).re ≤ ‖C.toEuclideanLin w‖ ^ 2 := by
    intro w
    have hident : Cᴴ * C = H + (((r - 1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) •
        (((U : Mat n) - (D : Mat n))ᴴ * ((U : Mat n) - (D : Mat n))) := by
      have hU : (U : Mat n)ᴴ * (U : Mat n) = 1 := Unitary.coe_star_mul_self U
      have hD : (D : Mat n)ᴴ * (D : Mat n) = 1 := Unitary.coe_star_mul_self D
      simp only [C, H, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hU, hD, star_trivial]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Complex.real_smul]
      push_cast; ring
    have h1 : ((‖C.toEuclideanLin w‖ ^ 2 : ℝ) : ℂ) = inner ℂ w (H.toEuclideanLin w) +
        (((r - 1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) * ((‖((U : Mat n) - (D : Mat n)).toEuclideanLin w‖ ^ 2 : ℝ) : ℂ) := by
      rw [norm_sq_toEuclideanLin_eq_inner, hident]
      have hlin : (H + (((r - 1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) •
          (((U : Mat n) - (D : Mat n))ᴴ * ((U : Mat n) - (D : Mat n)))).toEuclideanLin w =
          H.toEuclideanLin w + (((r - 1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) •
            (((U : Mat n) - (D : Mat n))ᴴ * ((U : Mat n) - (D : Mat n))).toEuclideanLin w := by
        ext r'; simp [toEuclideanLin_apply_eq]
      rw [hlin, inner_add_right, inner_smul_right, ← norm_sq_toEuclideanLin_eq_inner]
    have hre := congr_arg Complex.re h1
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    nlinarith [sq_nonneg (r - 1 / 2), sq_nonneg ‖((U : Mat n) - (D : Mat n)).toEuclideanLin w‖]
  have hE2 : (E2.card : ℝ) / ((n : ℝ) + 1) ≤ 2 * (1 / Real.sqrt (2 * (L : ℝ) + 1) + τ) := by
    have hbern : (1 / 2 : ℝ) ≤ (1 - 4 * α ^ 2) ^ L := by
      have h1 : 1 - (L : ℝ) * (4 * α ^ 2) ≤ (1 - 4 * α ^ 2) ^ L := by
        have hlt : -(2 : ℝ) ≤ -(4 * α ^ 2) := by
          have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          nlinarith
        have h := one_add_mul_le_pow hlt L
        rw [← sub_eq_add_neg] at h
        linarith
      linarith
    have hT_pow_nonneg : ∀ i, 0 ≤ (inner ℂ (v i) ((T ^ L).toEuclideanLin (v i))).re := by
      intro i
      have h1 := jensen_hermitian_pow (L := L) T hT_herm hT_eig_nonneg (v i) (v.orthonormal.1 i)
      have h2 : 0 ≤ (inner ℂ (v i) (T.toEuclideanLin (v i))).re := by
        have hexp : v i = ∑ j : Fin (n + 1), inner ℂ (hT_herm.eigenvectorBasis j) (v i) • hT_herm.eigenvectorBasis j :=
          (hT_herm.eigenvectorBasis.sum_repr' (v i)).symm
        have hTlin : T.toEuclideanLin (v i) = ∑ j : Fin (n + 1),
            (inner ℂ (hT_herm.eigenvectorBasis j) (v i) * (hT_herm.eigenvalues j : ℂ)) •
              hT_herm.eigenvectorBasis j := by
          conv_lhs => rw [hexp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]
          have h4 : T.toEuclideanLin (hT_herm.eigenvectorBasis j) =
              (hT_herm.eigenvalues j : ℂ) • hT_herm.eigenvectorBasis j := by
            ext r'; simpa [toEuclideanLin_apply_eq] using congr_fun (hT_herm.mulVec_eigenvectorBasis j) r'
          rw [h4, smul_smul]
        rw [hTlin, inner_sum, Complex.re_sum]
        refine Finset.sum_nonneg fun j _ => ?_
        rw [inner_smul_right]
        have hconj : inner ℂ (v i) (hT_herm.eigenvectorBasis j) =
            (starRingEnd ℂ) (inner ℂ (hT_herm.eigenvectorBasis j) (v i)) := (inner_conj_symm _ _).symm
        rw [hconj]
        have hmul : inner ℂ (hT_herm.eigenvectorBasis j) (v i) * (hT_herm.eigenvalues j : ℂ) *
            (starRingEnd ℂ) (inner ℂ (hT_herm.eigenvectorBasis j) (v i)) =
            ((‖inner ℂ (hT_herm.eigenvectorBasis j) (v i)‖ ^ 2 * hT_herm.eigenvalues j : ℝ) : ℂ) := by
          have : inner ℂ (hT_herm.eigenvectorBasis j) (v i) *
              (starRingEnd ℂ) (inner ℂ (hT_herm.eigenvectorBasis j) (v i)) =
              ((‖inner ℂ (hT_herm.eigenvectorBasis j) (v i)‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj']; simp
          calc _ = (inner ℂ (hT_herm.eigenvectorBasis j) (v i) *
                (starRingEnd ℂ) (inner ℂ (hT_herm.eigenvectorBasis j) (v i))) *
                (hT_herm.eigenvalues j : ℂ) := by ring
            _ = _ := by rw [this]; push_cast; ring
        rw [hmul, Complex.ofReal_re]
        exact mul_nonneg (sq_nonneg _) (hT_eig_nonneg j)
      exact (pow_nonneg h2 L).trans h1
    have hE2_sum : (1 / 2 : ℝ) * (E2.card : ℝ) ≤ ((T ^ L).trace).re := by
      have htr_eq : ((T ^ L).trace).re = ∑ i : Fin (n + 1), (inner ℂ (v i) ((T ^ L).toEuclideanLin (v i))).re := by
        rw [← Complex.re_sum]
        congr 1
        have h1 : (T ^ L).trace = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (n + 1))) (T ^ L).toEuclideanLin := by
          rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis]
          congr 1; ext i j
          rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, toEuclideanLin_apply_eq]
          simp [EuclideanSpace.basisFun_apply]
        rw [h1, LinearMap.trace_eq_matrix_trace ℂ v.toBasis]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [v.coe_toBasis_repr_apply, v.repr_apply_apply]
      rw [htr_eq]
      calc (1 / 2 : ℝ) * (E2.card : ℝ)
          = ∑ _i ∈ E2, (1 / 2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ i ∈ E2, (inner ℂ (v i) ((T ^ L).toEuclideanLin (v i))).re := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hiE : hS.eigenvalues i < α ^ 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            have hiCS : ‖(C - S).toEuclideanLin (v i)‖ < α := (Finset.mem_filter.mp hi).2
            have hSv : ‖S.toEuclideanLin (v i)‖ < α := by
              have h1 := norm_sq_toEuclideanLin_eq_inner S (v i)
              have h2 : (Sᴴ * S).toEuclideanLin (v i) = (hS.eigenvalues i : ℂ) • v i := by
                ext r'; simpa [toEuclideanLin_apply_eq] using congr_fun (hS.mulVec_eigenvectorBasis i) r'
              rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, v.orthonormal.1 i] at h1
              have hre := congr_arg Complex.re h1
              rw [Complex.ofReal_re] at hre
              simp at hre
              nlinarith [norm_nonneg (S.toEuclideanLin (v i))]
            have hCv : ‖C.toEuclideanLin (v i)‖ < 2 * α := by
              have hadd : C.toEuclideanLin (v i) = S.toEuclideanLin (v i) + (C - S).toEuclideanLin (v i) := by
                ext r'; simp [toEuclideanLin_apply_eq]
              rw [hadd]
              linarith [norm_add_le (S.toEuclideanLin (v i)) ((C - S).toEuclideanLin (v i))]
            have hTv : 1 - 4 * α ^ 2 ≤ (inner ℂ (v i) (T.toEuclideanLin (v i))).re := by
              have hlin : T.toEuclideanLin (v i) = v i - H.toEuclideanLin (v i) := by
                ext r'; simp [T, toEuclideanLin_apply_eq]
              rw [hlin, inner_sub_right, inner_self_eq_norm_sq_to_K, v.orthonormal.1 i]
              simp
              have hHle := hCH (v i)
              nlinarith [norm_nonneg (C.toEuclideanLin (v i))]
            have h1sub_nonneg : 0 ≤ 1 - 4 * α ^ 2 := by
              have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
              nlinarith
            calc (1 / 2 : ℝ) ≤ (1 - 4 * α ^ 2) ^ L := hbern
              _ ≤ (inner ℂ (v i) (T.toEuclideanLin (v i))).re ^ L :=
                  pow_le_pow_left₀ h1sub_nonneg hTv L
              _ ≤ (inner ℂ (v i) ((T ^ L).toEuclideanLin (v i))).re :=
                  jensen_hermitian_pow T hT_herm hT_eig_nonneg (v i) (v.orthonormal.1 i)
        _ ≤ ∑ i : Fin (n + 1), (inner ℂ (v i) ((T ^ L).toEuclideanLin (v i))).re :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hT_pow_nonneg i)
    have htr_le := trace_one_sub_H_pow_le hL U D τ hτ htr
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hn1]
    have htr_le' : ((T ^ L).trace).re ≤ (1 / Real.sqrt (2 * (L : ℝ) + 1) + τ) * ((n : ℝ) + 1) := by
      rwa [div_le_iff₀ hn1] at htr_le
    linarith
  rw [hE_card, add_div]
  linarith

set_option maxHeartbeats 1600000 in
lemma master_contraction {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, ApproximatelyUnitarySequences)) :
    ∃ (w : ApproximatelyUnitarySequences) (H : C(I × K, ApproximatelyUnitarySequences)),
      (∀ y, H (0, y) = f y) ∧
      (∀ y, H (1, y) = w) ∧
      (∀ r y1 y2, f y1 = f y2 → H (r, y1) = H (r, y2)) := by
  -- For each level m ≥ 4, find a threshold N_m and for each n ≥ N_m a good diagonal unitary D_{m,n}
  have hlevel : ∀ m : ℕ, 4 ≤ m →
      ∃ N_m : ℕ, ∀ n ≥ N_m, ∃ D : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
        ∀ (α : ℝ), (1 / (m : ℝ)) ≤ α → α ≤ 1 / 4 →
          ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ y : K,
            let S : Mat n := (1 - r : ℝ) • matrixAt (f y).1 n + r • (D : Mat n)
            let hS := Matrix.isHermitian_conjTranspose_mul_self S
            ((Finset.univ.filter fun i : Fin (n + 1) => hS.eigenvalues i < α ^ 2).card : ℝ) / ((n : ℝ) + 1) ≤
              16 * α := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let η : ℝ := 1 / (m : ℝ) ^ 2
    have hη_pos : 0 < η := by positivity
    obtain ⟨M, pts, hpts⟩ := exists_finite_net f η hη_pos
    obtain ⟨N_def, hN_def⟩ := uniform_defect_tendsto_zero f η hη_pos
    let Lmax : ℕ := m ^ 2
    have hLmax_pos : 0 < Lmax := by positivity
    let N_tr : ℕ := M * Lmax * Nat.factorial Lmax * (2 * Lmax + 1)
    refine ⟨max N_def N_tr, fun n hn => ?_⟩
    have hn_def : N_def ≤ n := le_trans (le_max_left _ _) hn
    have hn_tr : N_tr ≤ n := le_trans (le_max_right _ _) hn
    have hUs : ∀ j : Fin M, ∃ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
        ‖(U : Mat n) - matrixAt (f (pts j)).1 n‖ ≤
          ‖(matrixAt (f (pts j)).1 n)ᴴ * matrixAt (f (pts j)).1 n - 1‖ :=
      fun j => exists_unitary_close (matrixAt (f (pts j)).1 n) ((f (pts j)).2.1 n)
    choose Us hUs using hUs
    obtain ⟨D, hD⟩ := exists_good_diag_unitary hLmax_pos Us
    refine ⟨D, fun α hα_lo hα_hi r hr0 hr1 y => ?_⟩
    intro S hS
    have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
    obtain ⟨j, hj⟩ := hpts y
    let L : ℕ := Nat.floor (1 / (8 * α ^ 2))
    have hL_ge : 1 ≤ L := by
      have h1 : (1 : ℝ) ≤ 1 / (8 * α ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      exact Nat.le_floor (by simpa using h1)
    have hL_le : L ≤ Lmax := by
      have h1 : (L : ℝ) ≤ 1 / (8 * α ^ 2) := Nat.floor_le (by positivity)
      have h2 : 1 / (8 * α ^ 2) ≤ (m : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hαm : 1 ≤ α * (m : ℝ) := by
          rwa [div_le_iff₀ hm_pos] at hα_lo
        nlinarith
      exact_mod_cast (h1.trans h2)
    have h4αL : 4 * α ^ 2 * (L : ℝ) ≤ 1 / 2 := by
      have h1 : (L : ℝ) ≤ 1 / (8 * α ^ 2) := Nat.floor_le (by positivity)
      have h2 : 4 * α ^ 2 * (1 / (8 * α ^ 2)) = 1 / 2 := by
        field_simp [hα_pos.ne']; ring
      nlinarith
    have hτ : Real.sqrt ((M : ℝ) * (Lmax : ℝ) * (Nat.factorial Lmax : ℝ) / ((n : ℝ) + 1)) ≤
        1 / Real.sqrt (2 * (L : ℝ) + 1) := by
      rw [show 1 / Real.sqrt (2 * (L : ℝ) + 1) = Real.sqrt (1 / (2 * (L : ℝ) + 1)) by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h1 : (N_tr : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (hn_tr.trans (Nat.le_succ n))
      have h2 : 2 * (L : ℝ) + 1 ≤ 2 * (Lmax : ℝ) + 1 := by
        have : (L : ℝ) ≤ (Lmax : ℝ) := by exact_mod_cast hL_le
        linarith
      have h3 : (M : ℝ) * (Lmax : ℝ) * (Nat.factorial Lmax : ℝ) * (2 * (Lmax : ℝ) + 1) = (N_tr : ℝ) := by
        simp only [N_tr]; push_cast; ring
      nlinarith [show 0 ≤ (M : ℝ) * (Lmax : ℝ) * (Nat.factorial Lmax : ℝ) by positivity]
    have htr_L : ∀ k : ℕ, 1 ≤ k → k ≤ L →
        ‖(((Us j : Mat n)ᴴ * (D : Mat n)) ^ k).trace‖ / ((n : ℝ) + 1) ≤
          1 / Real.sqrt (2 * (L : ℝ) + 1) :=
      fun k hk1 hkL => (hD j k hk1 (hkL.trans hL_le)).trans hτ
    have hbound := small_sv_count_bound (L := L) hL_ge S (Us j) D r α
      (1 / Real.sqrt (2 * (L : ℝ) + 1)) hr0 hr1 hα_pos (by positivity) h4αL htr_L
    let C : Mat n := (1 - r : ℝ) • (Us j : Mat n) + r • (D : Mat n)
    have hCS : ‖C - S‖ / Real.sqrt ((n : ℝ) + 1) ≤ 2 * η := by
      have hsub : C - S = (1 - r : ℝ) • ((Us j : Mat n) - matrixAt (f y).1 n) := by
        simp only [C, S, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
      have htri : ‖(Us j : Mat n) - matrixAt (f y).1 n‖ ≤
          ‖(Us j : Mat n) - matrixAt (f (pts j)).1 n‖ +
          ‖matrixAt (f (pts j)).1 n - matrixAt (f y).1 n‖ := by
        have := norm_add_le ((Us j : Mat n) - matrixAt (f (pts j)).1 n)
          (matrixAt (f (pts j)).1 n - matrixAt (f y).1 n)
        simpa [sub_add_sub_cancel] using this
      have h1 : ‖(Us j : Mat n) - matrixAt (f (pts j)).1 n‖ / Real.sqrt ((n : ℝ) + 1) ≤ η :=
        (div_le_div_of_nonneg_right (hUs j) (sqrt_n_pos n).le).trans (hN_def n hn_def (pts j)).le
      have h2 : ‖matrixAt (f (pts j)).1 n - matrixAt (f y).1 n‖ / Real.sqrt ((n : ℝ) + 1) ≤ η := by
        have hsym := norm_matrixAt_sub_div_le (f y).1 (f (pts j)).1 n
        rw [norm_sub_rev] at hsym
        exact hsym.trans hj.le
      calc (1 - r) * ‖(Us j : Mat n) - matrixAt (f y).1 n‖ / Real.sqrt ((n : ℝ) + 1)
          ≤ 1 * ‖(Us j : Mat n) - matrixAt (f y).1 n‖ / Real.sqrt ((n : ℝ) + 1) := by
            gcongr; linarith
        _ = ‖(Us j : Mat n) - matrixAt (f y).1 n‖ / Real.sqrt ((n : ℝ) + 1) := by rw [one_mul]
        _ ≤ (‖(Us j : Mat n) - matrixAt (f (pts j)).1 n‖ +
              ‖matrixAt (f (pts j)).1 n - matrixAt (f y).1 n‖) / Real.sqrt ((n : ℝ) + 1) :=
            div_le_div_of_nonneg_right htri (sqrt_n_pos n).le
        _ = ‖(Us j : Mat n) - matrixAt (f (pts j)).1 n‖ / Real.sqrt ((n : ℝ) + 1) +
              ‖matrixAt (f (pts j)).1 n - matrixAt (f y).1 n‖ / Real.sqrt ((n : ℝ) + 1) := add_div _ _ _
        _ ≤ η + η := add_le_add h1 h2
        _ = 2 * η := by ring
    have hterm1 : (‖C - S‖ / Real.sqrt ((n : ℝ) + 1)) ^ 2 / α ^ 2 ≤ 4 * α := by
      have hsq : (‖C - S‖ / Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ (2 * η) ^ 2 := by
        nlinarith [div_nonneg (norm_nonneg (C - S)) (sqrt_n_pos n).le]
      have hdiv : (‖C - S‖ / Real.sqrt ((n : ℝ) + 1)) ^ 2 / α ^ 2 ≤ (2 * η) ^ 2 / α ^ 2 :=
        div_le_div_of_nonneg_right hsq (sq_nonneg α)
      have hηα : (2 * η) ^ 2 / α ^ 2 ≤ 4 * α := by
        rw [div_le_iff₀ (sq_pos_of_pos hα_pos)]
        have hαm : 1 ≤ α * (m : ℝ) := by rwa [div_le_iff₀ hm_pos] at hα_lo
        have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hη_eq : η * (m : ℝ) ^ 2 = 1 := by simp only [η]; field_simp
        have h1 : η ^ 2 ≤ α ^ 3 := by
          have : 1 ≤ α ^ 3 * (m : ℝ) ^ 3 := by
            have := pow_le_pow_left₀ zero_le_one hαm 3
            simpa [mul_pow] using this
          have h3 : (1 : ℝ) ≤ α ^ 3 * (m : ℝ) ^ 4 := by nlinarith [pow_pos hm_pos 3]
          calc η ^ 2 = 1 / (m : ℝ) ^ 4 := by simp only [η]; ring
            _ ≤ α ^ 3 := by rw [div_le_iff₀ (by positivity)]; linarith
        nlinarith
      exact hdiv.trans hηα
    have hterm2 : 2 * (1 / Real.sqrt (2 * (L : ℝ) + 1) + 1 / Real.sqrt (2 * (L : ℝ) + 1)) ≤ 12 * α := by
      have hL_gt : 1 / (8 * α ^ 2) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
      have h2L1 : 1 / (9 * α ^ 2) ≤ 2 * (L : ℝ) + 1 := by
        have hhalf : 2 * (1 / (8 * α ^ 2)) = 1 / (4 * α ^ 2) := by ring
        have h1 : 1 / (4 * α ^ 2) - 1 < 2 * (L : ℝ) + 1 := by linarith
        have h2 : 1 / (9 * α ^ 2) ≤ 1 / (4 * α ^ 2) - 1 := by
          have hα2 : α ^ 2 ≤ 1 / 16 := by nlinarith
          have h9 : (0 : ℝ) < 9 * α ^ 2 := by positivity
          have h4 : (0 : ℝ) < 4 * α ^ 2 := by positivity
          have : 1 / (4 * α ^ 2) - 1 / (9 * α ^ 2) = 5 / (36 * α ^ 2) := by
            field_simp [hα_pos.ne']; ring
          have : (1 : ℝ) ≤ 5 / (36 * α ^ 2) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith
          linarith
        linarith
      have hsqrt_ge : 1 / (3 * α) ≤ Real.sqrt (2 * (L : ℝ) + 1) := by
        have hsq : (1 / (3 * α)) ^ 2 = 1 / (9 * α ^ 2) := by ring
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (3 * α)), hsq]
        exact Real.sqrt_le_sqrt h2L1
      have hinv : 1 / Real.sqrt (2 * (L : ℝ) + 1) ≤ 3 * α := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (show (0 : ℝ) ≤ 3 * α by positivity)
        have : 3 * α * (1 / (3 * α)) = 1 := by field_simp [hα_pos.ne']
        linarith
      linarith
    linarith
  -- Choose strictly increasing thresholds T_m for m ≥ 4
  choose N_raw hN_raw using hlevel
  let T : ℕ → ℕ := fun m => Nat.rec 0 (fun k tk => max (tk + 1) (if h : 4 ≤ k + 1 then N_raw (k + 1) h else 0)) m
  have hT_strict : ∀ m, T m < T (m + 1) := by
    intro m; simp only [T]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hT_mono : StrictMono T := strictMono_nat_of_lt_succ hT_strict
  have hT_ge : ∀ m (hm : 4 ≤ m), N_raw m hm ≤ T m := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [T, hm, ↓reduceDIte]
    exact le_max_right _ _
  -- For each n, pick the largest m such that T m ≤ n
  let levelOf : ℕ → ℕ := levelOfFn T
  have hT_ge_id : ∀ m, m ≤ T m := by
    intro m; induction m with
    | zero => simp [T]
    | succ m ih => have := hT_strict m; omega
  have hlevelOf_le : ∀ n, T (levelOf n) ≤ n := by
    intro n
    rcases finset_sup_zero_or_le T n (Finset.range (n + 2)) with h0 | hle
    · rw [show levelOf n = 0 from h0]; simp [T]
    · exact hle
  have hlevelOf_ge : ∀ m n, T m ≤ n → m ≤ levelOf n := by
    intro m n hmn
    exact levelOfFn_ge T m n (lt_of_le_of_lt (hT_ge_id m) (by omega)) hmn
  -- Choose D_n and δ_n for each n
  have hD_ex : ∀ n : ℕ, ∃ D : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      ∀ (hm : 4 ≤ levelOf n) (α : ℝ), (1 / (levelOf n : ℝ)) ≤ α → α ≤ 1 / 4 →
        ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ y : K,
          let S : Mat n := (1 - r : ℝ) • matrixAt (f y).1 n + r • (D : Mat n)
          let hS := Matrix.isHermitian_conjTranspose_mul_self S
          ((Finset.univ.filter fun i : Fin (n + 1) => hS.eigenvalues i < α ^ 2).card : ℝ) / ((n : ℝ) + 1) ≤
            16 * α := by
    intro n
    by_cases hm : 4 ≤ levelOf n
    · have hn : N_raw (levelOf n) hm ≤ n := (hT_ge (levelOf n) hm).trans (hlevelOf_le n)
      obtain ⟨D, hD⟩ := hN_raw (levelOf n) hm n hn
      exact ⟨D, fun _ => hD⟩
    · exact ⟨1, fun h => absurd h hm⟩
  choose Dseq hDseq using hD_ex
  let δseq : ℕ → ℝ := fun n => if 4 ≤ levelOf n then 1 / (levelOf n : ℝ) else 1
  have hδ_pos : ∀ n, 0 < δseq n := by
    intro n; dsimp only [δseq]; split_ifs with h
    · have : (0 : ℝ) < (levelOf n : ℝ) := by positivity
      positivity
    · norm_num
  have hδ_le_one : ∀ n, δseq n ≤ 1 := by
    intro n; dsimp only [δseq]; split_ifs with h
    · have : (1 : ℝ) ≤ (levelOf n : ℝ) := by exact_mod_cast (show 1 ≤ levelOf n by omega)
      exact (div_le_one (by positivity)).mpr this
    · norm_num
  -- Define w := mkSeq (fun n => Dseq n)
  let wSeq : MatrixSequences := mkSeq (fun n => (Dseq n : Mat n)) (fun n => isContraction_unitary (Dseq n))
  have hw_au : IsApproximatelyUnitary wSeq := by
    refine ⟨fun n => by rw [matrixAt_mkSeq]; exact isContraction_unitary (Dseq n), ?_, ?_⟩
    · have h0 : (fun n => ‖(matrixAt wSeq n)ᴴ * matrixAt wSeq n - 1‖ / Real.sqrt ((n : ℝ) + 1)) = fun _ => 0 := by
        ext n
        have hunit : (Dseq n : Mat n)ᴴ * (Dseq n : Mat n) = 1 := Unitary.coe_star_mul_self (Dseq n)
        rw [matrixAt_mkSeq, hunit, sub_self, norm_zero, zero_div]
      rw [h0]; exact tendsto_const_nhds
    · have h0 : (fun n => ‖matrixAt wSeq n * (matrixAt wSeq n)ᴴ - 1‖ / Real.sqrt ((n : ℝ) + 1)) = fun _ => 0 := by
        ext n
        have hunit : (Dseq n : Mat n)ᴴ * (Dseq n : Mat n) = 1 := Unitary.coe_star_mul_self (Dseq n)
        rw [frobenius_norm_left_defect_eq_right, matrixAt_mkSeq, hunit, sub_self, norm_zero, zero_div]
      rw [h0]; exact tendsto_const_nhds
  let w : ApproximatelyUnitarySequences := ⟨wSeq, hw_au⟩
  -- Define H(r, y):
  -- For r ≤ 1/2: s = 2r, linear interpolation (1-s) A_n(y) + s phiMap (δ_n) (A_n(y))
  -- For r ≥ 1/2: s = 2r - 1, phiMap (δ_n) ((1-s) A_n(y) + s D_n)
  let matH : I × K → ∀ n : ℕ, Mat n := fun p n =>
    if (p.1 : ℝ) ≤ 1 / 2 then
      (1 - 2 * (p.1 : ℝ)) • matrixAt (f p.2).1 n +
        (2 * (p.1 : ℝ)) • phiMap (δseq n) (matrixAt (f p.2).1 n)
    else
      phiMap (δseq n) ((2 - 2 * (p.1 : ℝ)) • matrixAt (f p.2).1 n +
        (2 * (p.1 : ℝ) - 1) • (Dseq n : Mat n))
  have hmatH_cont : ∀ p n v, ‖(matH p n).toEuclideanLin v‖ ≤ ‖v‖ := by
    intro p n v
    dsimp only [matH]
    split_ifs with h
    · exact isContraction_convex_comb _ _ (2 * (p.1 : ℝ)) (by linarith [p.1.2.1]) (by linarith)
        ((f p.2).2.1 n) (phiMap_contraction (hδ_pos n) _) v
    · exact phiMap_contraction (hδ_pos n) _ v
  let seqH : I × K → MatrixSequences := fun p => mkSeq (matH p) (hmatH_cont p)
  have hseqH_au : ∀ p : I × K, IsApproximatelyUnitary (seqH p) := by
    intro p
    have htend_right : Tendsto (fun n =>
        ‖(matrixAt (seqH p) n)ᴴ * matrixAt (seqH p) n - 1‖ / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      by_cases hp : (p.1 : ℝ) ≤ 1 / 2
      · obtain ⟨N0, hN0⟩ := uniform_defect_tendsto_zero f (ε / 3) (by linarith)
        refine ⟨N0, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (sqrt_n_pos n).le),
          matrixAt_mkSeq]
        dsimp only [matH]
        rw [if_pos hp]
        let A := matrixAt (f p.2).1 n
        let B := (1 - 2 * (p.1 : ℝ)) • A + (2 * (p.1 : ℝ)) • phiMap (δseq n) A
        have hBA : ‖B - A‖ ≤ ‖Aᴴ * A - 1‖ := by
          have hsub : B - A = (2 * (p.1 : ℝ)) • (phiMap (δseq n) A - A) := by
            dsimp only [B]; module
          rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.1])]
          calc 2 * (p.1 : ℝ) * ‖phiMap (δseq n) A - A‖
              ≤ 1 * ‖phiMap (δseq n) A - A‖ := by gcongr; linarith
            _ = ‖phiMap (δseq n) A - A‖ := one_mul _
            _ ≤ ‖Aᴴ * A - 1‖ := phiMap_sub_self_le (hδ_pos n) (hδ_le_one n) A ((f p.2).2.1 n)
        have htri : ‖Bᴴ * B - 1‖ ≤ ‖Bᴴ * B - Aᴴ * A‖ + ‖Aᴴ * A - 1‖ := by
          have := norm_add_le (Bᴴ * B - Aᴴ * A) (Aᴴ * A - 1)
          simpa [sub_add_sub_cancel] using this
        have hdef : ‖Bᴴ * B - Aᴴ * A‖ ≤ 2 * ‖B - A‖ :=
          defect_sub_le B A
            (isContraction_convex_comb _ _ (2 * (p.1 : ℝ)) (by linarith [p.1.2.1]) (by linarith)
              ((f p.2).2.1 n) (phiMap_contraction (hδ_pos n) _))
            ((f p.2).2.1 n)
        have htot : ‖Bᴴ * B - 1‖ / Real.sqrt ((n : ℝ) + 1) ≤
            3 * (‖Aᴴ * A - 1‖ / Real.sqrt ((n : ℝ) + 1)) := by
          have : ‖Bᴴ * B - 1‖ ≤ 3 * ‖Aᴴ * A - 1‖ := by linarith
          calc ‖Bᴴ * B - 1‖ / Real.sqrt ((n : ℝ) + 1)
              ≤ (3 * ‖Aᴴ * A - 1‖) / Real.sqrt ((n : ℝ) + 1) :=
                div_le_div_of_nonneg_right this (sqrt_n_pos n).le
            _ = 3 * (‖Aᴴ * A - 1‖ / Real.sqrt ((n : ℝ) + 1)) := by ring
        linarith [hN0 n hn p.2]
      · let m0 : ℕ := max 4 (Nat.ceil (16 / ε ^ 2) + 1)
        refine ⟨T m0, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (sqrt_n_pos n).le),
          matrixAt_mkSeq]
        dsimp only [matH]
        rw [if_neg hp]
        have hm0_le : m0 ≤ levelOf n := hlevelOf_ge m0 n hn
        have hm4 : 4 ≤ levelOf n := le_trans (le_max_left _ _) hm0_le
        have hδ_eq : δseq n = 1 / (levelOf n : ℝ) := if_pos hm4
        have hδ_le_quarter : δseq n ≤ 1 / 4 := by
          rw [hδ_eq]
          have : (4 : ℝ) ≤ (levelOf n : ℝ) := by exact_mod_cast hm4
          exact one_div_le_one_div_of_le (by norm_num) this
        let s : ℝ := 2 * (p.1 : ℝ) - 1
        have hs0 : 0 ≤ s := by linarith [not_le.mp hp]
        have hs1 : s ≤ 1 := by linarith [p.1.2.2]
        have h1s : 1 - s = 2 - 2 * (p.1 : ℝ) := by ring
        let S : Mat n := (1 - s : ℝ) • matrixAt (f p.2).1 n + s • (Dseq n : Mat n)
        have hSeq : (2 - 2 * (p.1 : ℝ)) • matrixAt (f p.2).1 n + (2 * (p.1 : ℝ) - 1) • (Dseq n : Mat n) = S := by
          dsimp only [S]; rw [h1s]
        rw [hSeq]
        have hdef := phiMap_defect_le (hδ_pos n) S
        have hcnt := hDseq n hm4 (δseq n) (by rw [hδ_eq]) hδ_le_quarter s hs0 hs1 p.2
        have hsq : (‖(phiMap (δseq n) S)ᴴ * phiMap (δseq n) S - 1‖ / Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤
            16 * δseq n := by
          rw [div_pow, sq_sqrt_n n]
          exact (div_le_div_of_nonneg_right hdef (by positivity)).trans hcnt
        have hlt : 16 * δseq n < ε ^ 2 := by
          rw [hδ_eq, mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (levelOf n : ℝ))]
          have h1 : 16 / ε ^ 2 < (m0 : ℝ) := by
            have : (Nat.ceil (16 / ε ^ 2) + 1 : ℕ) ≤ m0 := le_max_right _ _
            have h2 : (Nat.ceil (16 / ε ^ 2) : ℝ) + 1 ≤ (m0 : ℝ) := by exact_mod_cast this
            linarith [Nat.le_ceil (16 / ε ^ 2)]
          have h2 : (m0 : ℝ) ≤ (levelOf n : ℝ) := by exact_mod_cast hm0_le
          have h3 : 16 / ε ^ 2 < (levelOf n : ℝ) := lt_of_lt_of_le h1 h2
          rwa [div_lt_iff₀ (sq_pos_of_pos hε), mul_comm] at h3
        nlinarith [div_nonneg (norm_nonneg ((phiMap (δseq n) S)ᴴ * phiMap (δseq n) S - 1)) (sqrt_n_pos n).le]
    refine ⟨fun n => by rw [matrixAt_mkSeq]; exact hmatH_cont p n, htend_right, ?_⟩
    have heq : (fun n => ‖matrixAt (seqH p) n * (matrixAt (seqH p) n)ᴴ - 1‖ / Real.sqrt ((n : ℝ) + 1)) =
        (fun n => ‖(matrixAt (seqH p) n)ᴴ * matrixAt (seqH p) n - 1‖ / Real.sqrt ((n : ℝ) + 1)) := by
      ext n; rw [frobenius_norm_left_defect_eq_right]
    rw [heq]
    exact htend_right
  -- Continuity of seqH : I × K → MatrixSequences
  have hcont_seqH : Continuous seqH := by
    -- Split into two closed halves I1 = {r ≤ 1/2} and I2 = {r ≥ 1/2} using continuous_iff_continuousAt
    rw [continuous_iff_continuousAt]
    intro p0
    rw [Metric.continuousAt_iff']
    intro ε hε
    -- First prove continuity of the two pieces separately!
    let matH1 : I × K → ∀ n : ℕ, Mat n := fun p n =>
      let s : ℝ := min (2 * (p.1 : ℝ)) 1
      (1 - s) • matrixAt (f p.2).1 n + s • phiMap (δseq n) (matrixAt (f p.2).1 n)
    let matH2 : I × K → ∀ n : ℕ, Mat n := fun p n =>
      let s : ℝ := max (2 * (p.1 : ℝ) - 1) 0
      phiMap (δseq n) ((1 - s) • matrixAt (f p.2).1 n + s • (Dseq n : Mat n))
    have hmatH_eq : ∀ p n, matH p n = if (p.1 : ℝ) ≤ 1 / 2 then matH1 p n else matH2 p n := by
      intro p n
      dsimp only [matH, matH1, matH2]
      split_ifs with h
      · have hs : min (2 * (p.1 : ℝ)) 1 = 2 * (p.1 : ℝ) := min_eq_left (by linarith)
        rw [hs]
      · have hs : max (2 * (p.1 : ℝ) - 1) 0 = 2 * (p.1 : ℝ) - 1 := max_eq_left (by linarith)
        rw [hs, show 1 - (2 * (p.1 : ℝ) - 1) = 2 - 2 * (p.1 : ℝ) by ring]
    have hseam : ∀ p : I × K, (p.1 : ℝ) = 1 / 2 → ∀ n, matH1 p n = matH2 p n := by
      intro p hp n
      dsimp only [matH1, matH2]
      rw [hp, show min (2 * (1 / 2 : ℝ)) 1 = 1 by norm_num,
        show max (2 * (1 / 2 : ℝ) - 1) 0 = 0 by norm_num]
      simp
    -- Continuity of matH1 at p0 (uniformly over n):
    have hcont1 : ∃ U1 ∈ 𝓝 p0, ∀ p ∈ U1, ∀ n,
        ‖matH1 p n - matH1 p0 n‖ / Real.sqrt ((n : ℝ) + 1) < ε / 2 := by
      obtain ⟨N1, hN1⟩ := uniform_defect_tendsto_zero f (ε / 8) (by linarith)
      let L1 : ℝ := 2 + ∑ n ∈ Finset.range N1, (1 / δseq n + 1 / δseq n ^ 3)
      have hL1_pos : 0 < L1 := by
        have : 0 ≤ ∑ n ∈ Finset.range N1, (1 / δseq n + 1 / δseq n ^ 3) :=
          Finset.sum_nonneg fun n _ => by have := hδ_pos n; positivity
        linarith
      have hL1_ge : ∀ n < N1, 1 / δseq n + 1 / δseq n ^ 3 ≤ L1 := by
        intro n hn
        have hle : 1 / δseq n + 1 / δseq n ^ 3 ≤
            ∑ k ∈ Finset.range N1, (1 / δseq k + 1 / δseq k ^ 3) :=
          Finset.single_le_sum (f := fun k => 1 / δseq k + 1 / δseq k ^ 3)
            (fun k _ => by have := hδ_pos k; positivity) (Finset.mem_range.mpr hn)
        linarith
      have hcont_f : ContinuousAt (fun p : I × K => (f p.2).1) p0 :=
        (continuous_subtype_val.comp (f.continuous.comp continuous_snd)).continuousAt
      have hcont_s : ContinuousAt (fun p : I × K => min (2 * (p.1 : ℝ)) 1) p0 := by
        fun_prop
      have hU_f : {p : I × K | ‖(f p.2).1 - (f p0.2).1‖ < ε / (8 * L1)} ∈ 𝓝 p0 := by
        have h := Metric.continuousAt_iff'.mp hcont_f (ε / (8 * L1)) (by positivity)
        exact Filter.eventually_iff.mp (by simpa [dist_eq_norm] using h)
      have hU_s : {p : I × K | |min (2 * (p.1 : ℝ)) 1 - min (2 * (p0.1 : ℝ)) 1| < ε / 16} ∈ 𝓝 p0 := by
        have h := Metric.continuousAt_iff'.mp hcont_s (ε / 16) (by positivity)
        exact Filter.eventually_iff.mp (by simpa [Real.dist_eq] using h)
      refine ⟨{p : I × K | ‖(f p.2).1 - (f p0.2).1‖ < ε / (8 * L1)} ∩
          {p : I × K | |min (2 * (p.1 : ℝ)) 1 - min (2 * (p0.1 : ℝ)) 1| < ε / 16},
        Filter.inter_mem hU_f hU_s, ?_⟩
      intro p ⟨hpf, hps⟩ n
      let s := min (2 * (p.1 : ℝ)) 1
      let s0 := min (2 * (p0.1 : ℝ)) 1
      have hs0_0 : 0 ≤ s0 := le_min (by linarith [p0.1.2.1]) zero_le_one
      have hs0_1 : s0 ≤ 1 := min_le_right _ _
      have hs_0 : 0 ≤ s := le_min (by linarith [p.1.2.1]) zero_le_one
      have hs_1 : s ≤ 1 := min_le_right _ _
      let A := matrixAt (f p.2).1 n
      let A0 := matrixAt (f p0.2).1 n
      by_cases hn : N1 ≤ n
      · have h1 : ‖matH1 p n - A‖ / Real.sqrt ((n : ℝ) + 1) < ε / 8 := by
          have hsub : matH1 p n - A = s • (phiMap (δseq n) A - A) := by
            dsimp only [matH1, s, A]; module
          rw [hsub, norm_smul, Real.norm_of_nonneg hs_0]
          calc s * ‖phiMap (δseq n) A - A‖ / Real.sqrt ((n : ℝ) + 1)
              ≤ 1 * ‖Aᴴ * A - 1‖ / Real.sqrt ((n : ℝ) + 1) := by
                gcongr; exact phiMap_sub_self_le (hδ_pos n) (hδ_le_one n) A ((f p.2).2.1 n)
            _ = ‖Aᴴ * A - 1‖ / Real.sqrt ((n : ℝ) + 1) := by rw [one_mul]
            _ < ε / 8 := hN1 n hn p.2
        have h2 : ‖matH1 p0 n - A0‖ / Real.sqrt ((n : ℝ) + 1) < ε / 8 := by
          have hsub : matH1 p0 n - A0 = s0 • (phiMap (δseq n) A0 - A0) := by
            dsimp only [matH1, s0, A0]; module
          rw [hsub, norm_smul, Real.norm_of_nonneg hs0_0]
          calc s0 * ‖phiMap (δseq n) A0 - A0‖ / Real.sqrt ((n : ℝ) + 1)
              ≤ 1 * ‖A0ᴴ * A0 - 1‖ / Real.sqrt ((n : ℝ) + 1) := by
                gcongr; exact phiMap_sub_self_le (hδ_pos n) (hδ_le_one n) A0 ((f p0.2).2.1 n)
            _ = ‖A0ᴴ * A0 - 1‖ / Real.sqrt ((n : ℝ) + 1) := by rw [one_mul]
            _ < ε / 8 := hN1 n hn p0.2
        have h3 : ‖A - A0‖ / Real.sqrt ((n : ℝ) + 1) < ε / 8 := by
          calc ‖A - A0‖ / Real.sqrt ((n : ℝ) + 1)
              ≤ ‖(f p.2).1 - (f p0.2).1‖ := norm_matrixAt_sub_div_le (f p.2).1 (f p0.2).1 n
            _ < ε / (8 * L1) := hpf
            _ ≤ ε / 8 := by
                apply div_le_div_of_nonneg_left hε.le (by norm_num)
                have : 1 ≤ L1 := by
                  have : 0 ≤ ∑ k ∈ Finset.range N1, (1 / δseq k + 1 / δseq k ^ 3) :=
                    Finset.sum_nonneg fun k _ => by have := hδ_pos k; positivity
                  linarith
                linarith
        have htri : ‖matH1 p n - matH1 p0 n‖ ≤ ‖matH1 p n - A‖ + ‖A - A0‖ + ‖matH1 p0 n - A0‖ := by
          have h1' := norm_add_le (matH1 p n - A) (A - A0)
          have h2' := norm_add_le (matH1 p n - A0) (A0 - matH1 p0 n)
          rw [norm_sub_rev A0 (matH1 p0 n)] at h2'
          simp only [sub_add_sub_cancel] at h1' h2'
          linarith
        have hdiv := div_le_div_of_nonneg_right htri (sqrt_n_pos n).le
        rw [add_div, add_div] at hdiv
        linarith
      · push Not at hn
        have hsub : matH1 p n - matH1 p0 n =
            (1 - s) • (A - A0) + s • (phiMap (δseq n) A - phiMap (δseq n) A0) +
            (s - s0) • (phiMap (δseq n) A0 - A0) := by
          dsimp only [matH1, s, s0, A, A0]; module
        have hnorm_sub : ‖matH1 p n - matH1 p0 n‖ ≤
            (1 - s) * ‖A - A0‖ + s * ‖phiMap (δseq n) A - phiMap (δseq n) A0‖ +
            |s - s0| * ‖phiMap (δseq n) A0 - A0‖ := by
          rw [hsub]
          have h1 := norm_add_le ((1 - s) • (A - A0) + s • (phiMap (δseq n) A - phiMap (δseq n) A0))
            ((s - s0) • (phiMap (δseq n) A0 - A0))
          have h2 := norm_add_le ((1 - s) • (A - A0)) (s • (phiMap (δseq n) A - phiMap (δseq n) A0))
          rw [norm_smul, Real.norm_eq_abs] at h1
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hs_0] at h2
          linarith
        have hlip := phiMap_lipschitz (hδ_pos n) A A0 ((f p.2).2.1 n) ((f p0.2).2.1 n)
        have hnormA0 : ‖phiMap (δseq n) A0 - A0‖ ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
          have h1 := frobenius_norm_le_sqrt_of_contraction (phiMap (δseq n) A0)
            (phiMap_contraction (hδ_pos n) A0)
          have h2 := frobenius_norm_le_sqrt_of_contraction A0 ((f p0.2).2.1 n)
          linarith [norm_sub_le (phiMap (δseq n) A0) A0]
        have hAA0 : ‖A - A0‖ / Real.sqrt ((n : ℝ) + 1) < ε / (8 * L1) :=
          (norm_matrixAt_sub_div_le (f p.2).1 (f p0.2).1 n).trans_lt hpf
        have hbound : ‖matH1 p n - matH1 p0 n‖ / Real.sqrt ((n : ℝ) + 1) ≤
            (1 + L1) * (‖A - A0‖ / Real.sqrt ((n : ℝ) + 1)) + 2 * |s - s0| := by
          have h1 : (1 - s) * ‖A - A0‖ ≤ 1 * ‖A - A0‖ := by gcongr; linarith
          have h2 : s * ‖phiMap (δseq n) A - phiMap (δseq n) A0‖ ≤ L1 * ‖A - A0‖ := by
            calc s * ‖phiMap (δseq n) A - phiMap (δseq n) A0‖
                ≤ 1 * ((1 / δseq n + 1 / δseq n ^ 3) * ‖A - A0‖) := by gcongr
              _ ≤ L1 * ‖A - A0‖ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (hL1_ge n hn) (norm_nonneg _)
          have h3 : |s - s0| * ‖phiMap (δseq n) A0 - A0‖ ≤ 2 * |s - s0| * Real.sqrt ((n : ℝ) + 1) := by
            have := mul_le_mul_of_nonneg_left hnormA0 (abs_nonneg (s - s0))
            linarith
          rw [div_le_iff₀ (sqrt_n_pos n)]
          have hcancel : (1 + L1) * (‖A - A0‖ / Real.sqrt ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1) =
              (1 + L1) * ‖A - A0‖ := by
            field_simp [(sqrt_n_pos n).ne']
          linarith
        have h1L1 : (1 + L1) * (ε / (8 * L1)) ≤ ε / 4 := by
          have hL1_ge1 : 1 ≤ L1 := by
            have : 0 ≤ ∑ k ∈ Finset.range N1, (1 / δseq k + 1 / δseq k ^ 3) :=
              Finset.sum_nonneg fun k _ => by have := hδ_pos k; positivity
            linarith
          have : (1 + L1) / (8 * L1) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          calc (1 + L1) * (ε / (8 * L1)) = ε * ((1 + L1) / (8 * L1)) := by ring
            _ ≤ ε * (1 / 4) := mul_le_mul_of_nonneg_left this hε.le
            _ = ε / 4 := by ring
        have hmul_lt : (1 + L1) * (‖A - A0‖ / Real.sqrt ((n : ℝ) + 1)) < (1 + L1) * (ε / (8 * L1)) :=
          mul_lt_mul_of_pos_left hAA0 (by linarith)
        linarith [show |s - s0| < ε / 16 from hps]
    -- Continuity of matH2 at p0 (uniformly over n):
    have hcont2 : ∃ U2 ∈ 𝓝 p0, ∀ p ∈ U2, ∀ n,
        ‖matH2 p n - matH2 p0 n‖ / Real.sqrt ((n : ℝ) + 1) < ε / 2 := by
      let m_α : ℕ := max 4 (Nat.ceil (1024 / ε ^ 2) + 1)
      let α : ℝ := 1 / (m_α : ℝ)
      have hm_α4 : 4 ≤ m_α := le_max_left _ _
      have hα_pos : 0 < α := by positivity
      have hα_le_quarter : α ≤ 1 / 4 := by
        have : (4 : ℝ) ≤ (m_α : ℝ) := by exact_mod_cast hm_α4
        exact one_div_le_one_div_of_le (by norm_num) this
      have h8sqrtα : 8 * Real.sqrt α < ε / 4 := by
        have h1 : 1024 / ε ^ 2 < (m_α : ℝ) := by
          have : (Nat.ceil (1024 / ε ^ 2) + 1 : ℕ) ≤ m_α := le_max_right _ _
          have h2 : (Nat.ceil (1024 / ε ^ 2) : ℝ) + 1 ≤ (m_α : ℝ) := by exact_mod_cast this
          linarith [Nat.le_ceil (1024 / ε ^ 2)]
        have hα_lt : α < ε ^ 2 / 1024 := by
          dsimp only [α]
          rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
          rwa [div_lt_iff₀ (sq_pos_of_pos hε), mul_comm] at h1
        have hsq : (8 * Real.sqrt α) ^ 2 < (ε / 4) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hα_pos.le]
          linarith
        nlinarith [Real.sqrt_nonneg α]
      let N2 : ℕ := T m_α
      let L2 : ℝ := 1 + (1 / α + 1 / α ^ 3) + ∑ n ∈ Finset.range N2, (1 / δseq n + 1 / δseq n ^ 3)
      have hL2_pos : 0 < L2 := by
        have : 0 ≤ ∑ n ∈ Finset.range N2, (1 / δseq n + 1 / δseq n ^ 3) :=
          Finset.sum_nonneg fun n _ => by have := hδ_pos n; positivity
        have : 0 < 1 / α + 1 / α ^ 3 := by positivity
        linarith
      have hL2_ge_α : 1 / α + 1 / α ^ 3 ≤ L2 := by
        have : 0 ≤ ∑ n ∈ Finset.range N2, (1 / δseq n + 1 / δseq n ^ 3) :=
          Finset.sum_nonneg fun n _ => by have := hδ_pos n; positivity
        linarith
      have hL2_ge_n : ∀ n < N2, 1 / δseq n + 1 / δseq n ^ 3 ≤ L2 := by
        intro n hn
        have hle : 1 / δseq n + 1 / δseq n ^ 3 ≤
            ∑ k ∈ Finset.range N2, (1 / δseq k + 1 / δseq k ^ 3) :=
          Finset.single_le_sum (f := fun k => 1 / δseq k + 1 / δseq k ^ 3)
            (fun k _ => by have := hδ_pos k; positivity) (Finset.mem_range.mpr hn)
        have : 0 < 1 / α + 1 / α ^ 3 := by positivity
        linarith
      have hcont_f : ContinuousAt (fun p : I × K => (f p.2).1) p0 :=
        (continuous_subtype_val.comp (f.continuous.comp continuous_snd)).continuousAt
      have hcont_s : ContinuousAt (fun p : I × K => max (2 * (p.1 : ℝ) - 1) 0) p0 := by
        fun_prop
      have hU_f : {p : I × K | ‖(f p.2).1 - (f p0.2).1‖ < ε / (8 * L2)} ∈ 𝓝 p0 := by
        have h := Metric.continuousAt_iff'.mp hcont_f (ε / (8 * L2)) (by positivity)
        exact Filter.eventually_iff.mp (by simpa [dist_eq_norm] using h)
      have hU_s : {p : I × K | |max (2 * (p.1 : ℝ) - 1) 0 - max (2 * (p0.1 : ℝ) - 1) 0| < ε / (16 * L2)} ∈ 𝓝 p0 := by
        have h := Metric.continuousAt_iff'.mp hcont_s (ε / (16 * L2)) (by positivity)
        exact Filter.eventually_iff.mp (by simpa [Real.dist_eq] using h)
      refine ⟨{p : I × K | ‖(f p.2).1 - (f p0.2).1‖ < ε / (8 * L2)} ∩
          {p : I × K | |max (2 * (p.1 : ℝ) - 1) 0 - max (2 * (p0.1 : ℝ) - 1) 0| < ε / (16 * L2)},
        Filter.inter_mem hU_f hU_s, ?_⟩
      intro p ⟨hpf, hps⟩ n
      let s := max (2 * (p.1 : ℝ) - 1) 0
      let s0 := max (2 * (p0.1 : ℝ) - 1) 0
      have hs_0 : 0 ≤ s := le_max_right _ _
      have hs_1 : s ≤ 1 := max_le (by linarith [p.1.2.2]) zero_le_one
      have hs0_0 : 0 ≤ s0 := le_max_right _ _
      have hs0_1 : s0 ≤ 1 := max_le (by linarith [p0.1.2.2]) zero_le_one
      let S : Mat n := (1 - s) • matrixAt (f p.2).1 n + s • (Dseq n : Mat n)
      let S0 : Mat n := (1 - s0) • matrixAt (f p0.2).1 n + s0 • (Dseq n : Mat n)
      have hS_cont : ∀ v, ‖S.toEuclideanLin v‖ ≤ ‖v‖ :=
        isContraction_convex_comb _ _ s hs_0 hs_1 ((f p.2).2.1 n) (isContraction_unitary (Dseq n))
      have hS0_cont : ∀ v, ‖S0.toEuclideanLin v‖ ≤ ‖v‖ :=
        isContraction_convex_comb _ _ s0 hs0_0 hs0_1 ((f p0.2).2.1 n) (isContraction_unitary (Dseq n))
      have hSS0 : ‖S - S0‖ / Real.sqrt ((n : ℝ) + 1) < ε / (4 * L2) := by
        have hsub : S - S0 = (1 - s) • (matrixAt (f p.2).1 n - matrixAt (f p0.2).1 n) +
            (s - s0) • ((Dseq n : Mat n) - matrixAt (f p0.2).1 n) := by
          dsimp only [S, S0]; module
        have hnorm1 : ‖S - S0‖ ≤ (1 - s) * ‖matrixAt (f p.2).1 n - matrixAt (f p0.2).1 n‖ +
            |s - s0| * ‖(Dseq n : Mat n) - matrixAt (f p0.2).1 n‖ := by
          rw [hsub]
          have h := norm_add_le ((1 - s) • (matrixAt (f p.2).1 n - matrixAt (f p0.2).1 n))
            ((s - s0) • ((Dseq n : Mat n) - matrixAt (f p0.2).1 n))
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_eq_abs] at h
          exact h
        have hnormD : ‖(Dseq n : Mat n) - matrixAt (f p0.2).1 n‖ ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
          have h1 := frobenius_norm_le_sqrt_of_contraction (Dseq n : Mat n) (isContraction_unitary (Dseq n))
          have h2 := frobenius_norm_le_sqrt_of_contraction (matrixAt (f p0.2).1 n) ((f p0.2).2.1 n)
          linarith [norm_sub_le (Dseq n : Mat n) (matrixAt (f p0.2).1 n)]
        have hdiv : ‖S - S0‖ / Real.sqrt ((n : ℝ) + 1) ≤
            ‖matrixAt (f p.2).1 n - matrixAt (f p0.2).1 n‖ / Real.sqrt ((n : ℝ) + 1) + 2 * |s - s0| := by
          rw [div_le_iff₀ (sqrt_n_pos n)]
          have h1 : (1 - s) * ‖matrixAt (f p.2).1 n - matrixAt (f p0.2).1 n‖ ≤
              1 * ‖matrixAt (f p.2).1 n - matrixAt (f p0.2).1 n‖ := by gcongr; linarith
          have h2 : |s - s0| * ‖(Dseq n : Mat n) - matrixAt (f p0.2).1 n‖ ≤
              2 * |s - s0| * Real.sqrt ((n : ℝ) + 1) := by
            have := mul_le_mul_of_nonneg_left hnormD (abs_nonneg (s - s0))
            linarith
          have hcancel : (‖matrixAt (f p.2).1 n - matrixAt (f p0.2).1 n‖ / Real.sqrt ((n : ℝ) + 1)) *
              Real.sqrt ((n : ℝ) + 1) = ‖matrixAt (f p.2).1 n - matrixAt (f p0.2).1 n‖ :=
            div_mul_cancel₀ _ (sqrt_n_pos n).ne'
          linarith
        have hAA0 : ‖matrixAt (f p.2).1 n - matrixAt (f p0.2).1 n‖ / Real.sqrt ((n : ℝ) + 1) < ε / (8 * L2) :=
          (norm_matrixAt_sub_div_le (f p.2).1 (f p0.2).1 n).trans_lt hpf
        have hsum : ε / (8 * L2) + 2 * (ε / (16 * L2)) = ε / (4 * L2) := by ring
        linarith [show |s - s0| < ε / (16 * L2) from hps, hsum]
      rcases le_or_gt N2 n with hn | hn
      · have hm_le : m_α ≤ levelOf n := hlevelOf_ge m_α n hn
        have hm4 : 4 ≤ levelOf n := le_trans hm_α4 hm_le
        have hδ_eq : δseq n = 1 / (levelOf n : ℝ) := if_pos hm4
        have hδα : δseq n ≤ α := by
          rw [hδ_eq]
          have : (m_α : ℝ) ≤ (levelOf n : ℝ) := by exact_mod_cast hm_le
          exact one_div_le_one_div_of_le (by positivity) this
        have h1 : ‖phiMap (δseq n) S - phiMap α S‖ / Real.sqrt ((n : ℝ) + 1) ≤ 4 * Real.sqrt α := by
          have hsq : (‖phiMap (δseq n) S - phiMap α S‖ / Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ (4 * Real.sqrt α) ^ 2 := by
            rw [div_pow, sq_sqrt_n n, mul_pow, Real.sq_sqrt hα_pos.le]
            have hle1 := phiMap_sub_phiMap_le (hδ_pos n) hδα S
            have hle2 := hDseq n hm4 α (by rwa [← hδ_eq]) hα_le_quarter s hs_0 hs_1 p.2
            have := (div_le_div_of_nonneg_right hle1 (by positivity)).trans hle2
            linarith
          nlinarith [div_nonneg (norm_nonneg (phiMap (δseq n) S - phiMap α S)) (sqrt_n_pos n).le,
            Real.sqrt_nonneg α]
        have h2 : ‖phiMap (δseq n) S0 - phiMap α S0‖ / Real.sqrt ((n : ℝ) + 1) ≤ 4 * Real.sqrt α := by
          have hsq : (‖phiMap (δseq n) S0 - phiMap α S0‖ / Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ (4 * Real.sqrt α) ^ 2 := by
            rw [div_pow, sq_sqrt_n n, mul_pow, Real.sq_sqrt hα_pos.le]
            have hle1 := phiMap_sub_phiMap_le (hδ_pos n) hδα S0
            have hle2 := hDseq n hm4 α (by rwa [← hδ_eq]) hα_le_quarter s0 hs0_0 hs0_1 p0.2
            have := (div_le_div_of_nonneg_right hle1 (by positivity)).trans hle2
            linarith
          nlinarith [div_nonneg (norm_nonneg (phiMap (δseq n) S0 - phiMap α S0)) (sqrt_n_pos n).le,
            Real.sqrt_nonneg α]
        have h3 : ‖phiMap α S - phiMap α S0‖ / Real.sqrt ((n : ℝ) + 1) < ε / 4 := by
          have hlip := phiMap_lipschitz hα_pos S S0 hS_cont hS0_cont
          calc ‖phiMap α S - phiMap α S0‖ / Real.sqrt ((n : ℝ) + 1)
              ≤ (1 / α + 1 / α ^ 3) * (‖S - S0‖ / Real.sqrt ((n : ℝ) + 1)) := by
                rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlip (sqrt_n_pos n).le
            _ ≤ L2 * (‖S - S0‖ / Real.sqrt ((n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right hL2_ge_α (div_nonneg (norm_nonneg _) (sqrt_n_pos n).le)
            _ < L2 * (ε / (4 * L2)) := mul_lt_mul_of_pos_left hSS0 hL2_pos
            _ = ε / 4 := by field_simp [hL2_pos.ne']
        have htri : ‖phiMap (δseq n) S - phiMap (δseq n) S0‖ ≤
            ‖phiMap (δseq n) S - phiMap α S‖ + ‖phiMap α S - phiMap α S0‖ +
            ‖phiMap (δseq n) S0 - phiMap α S0‖ := by
          have h1' := norm_add_le (phiMap (δseq n) S - phiMap α S) (phiMap α S - phiMap α S0)
          have h2' := norm_add_le (phiMap (δseq n) S - phiMap α S0) (phiMap α S0 - phiMap (δseq n) S0)
          rw [norm_sub_rev (phiMap α S0) (phiMap (δseq n) S0)] at h2'
          simp only [sub_add_sub_cancel] at h1' h2'
          linarith
        have hdiv := div_le_div_of_nonneg_right htri (sqrt_n_pos n).le
        rw [add_div, add_div] at hdiv
        change ‖phiMap (δseq n) S - phiMap (δseq n) S0‖ / Real.sqrt ((n : ℝ) + 1) < ε / 2
        linarith
      · have hlip := phiMap_lipschitz (hδ_pos n) S S0 hS_cont hS0_cont
        change ‖phiMap (δseq n) S - phiMap (δseq n) S0‖ / Real.sqrt ((n : ℝ) + 1) < ε / 2
        calc ‖phiMap (δseq n) S - phiMap (δseq n) S0‖ / Real.sqrt ((n : ℝ) + 1)
            ≤ (1 / δseq n + 1 / δseq n ^ 3) * (‖S - S0‖ / Real.sqrt ((n : ℝ) + 1)) := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlip (sqrt_n_pos n).le
          _ ≤ L2 * (‖S - S0‖ / Real.sqrt ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (hL2_ge_n n hn) (div_nonneg (norm_nonneg _) (sqrt_n_pos n).le)
          _ < L2 * (ε / (4 * L2)) := mul_lt_mul_of_pos_left hSS0 hL2_pos
          _ = ε / 4 := by field_simp [hL2_pos.ne']
          _ < ε / 2 := by linarith
    obtain ⟨U1, hU1, hU1_bound⟩ := hcont1
    obtain ⟨U2, hU2, hU2_bound⟩ := hcont2
    rcases lt_trichotomy (p0.1 : ℝ) (1 / 2) with hlt | heq | hgt
    · have hU_lt : {p : I × K | (p.1 : ℝ) < 1 / 2} ∈ 𝓝 p0 :=
        (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).mem_nhds hlt
      refine Filter.mem_of_superset (Filter.inter_mem hU1 hU_lt) fun p ⟨hp1, hplt⟩ => ?_
      change dist (seqH p) (seqH p0) < ε
      rw [dist_eq_norm]
      have hle : ‖seqH p - seqH p0‖ ≤ ε / 2 := by
        refine mkSeq_norm_sub_le _ _ _ _ (by linarith) fun n => ?_
        rw [hmatH_eq p n, hmatH_eq p0 n, if_pos hplt.le, if_pos hlt.le]
        exact (hU1_bound p hp1 n).le
      linarith
    · refine Filter.mem_of_superset (Filter.inter_mem hU1 hU2) fun p ⟨hp1, hp2⟩ => ?_
      change dist (seqH p) (seqH p0) < ε
      rw [dist_eq_norm]
      have hle : ‖seqH p - seqH p0‖ ≤ ε / 2 := by
        refine mkSeq_norm_sub_le _ _ _ _ (by linarith) fun n => ?_
        rw [hmatH_eq p n, hmatH_eq p0 n, if_pos heq.le]
        split_ifs with hp
        · exact (hU1_bound p hp1 n).le
        · rw [hseam p0 heq n]
          exact (hU2_bound p hp2 n).le
      linarith
    · have hU_gt : {p : I × K | 1 / 2 < (p.1 : ℝ)} ∈ 𝓝 p0 :=
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).mem_nhds hgt
      refine Filter.mem_of_superset (Filter.inter_mem hU2 hU_gt) fun p ⟨hp2, hpgt⟩ => ?_
      change dist (seqH p) (seqH p0) < ε
      rw [dist_eq_norm]
      have hle : ‖seqH p - seqH p0‖ ≤ ε / 2 := by
        refine mkSeq_norm_sub_le _ _ _ _ (by linarith) fun n => ?_
        rw [hmatH_eq p n, hmatH_eq p0 n, if_neg (not_le.mpr hpgt), if_neg (not_le.mpr hgt)]
        exact (hU2_bound p hp2 n).le
      linarith
  let H : C(I × K, ApproximatelyUnitarySequences) :=
    ⟨fun p => ⟨seqH p, hseqH_au p⟩, hcont_seqH.subtype_mk _⟩
  refine ⟨w, H, ?_, ?_, ?_⟩
  · intro y
    apply Subtype.ext
    apply Subtype.ext
    funext n
    change (1 / Real.sqrt ((n : ℝ) + 1)) • matH (0, y) n = (f y).1 n
    have hmat : matH (0, y) n = matrixAt (f y).1 n := by
      simp [matH]
    rw [hmat, matrixAt, smul_smul, one_div_mul_cancel (sqrt_n_pos n).ne', one_smul]
  · intro y
    apply Subtype.ext
    apply Subtype.ext
    funext n
    change (1 / Real.sqrt ((n : ℝ) + 1)) • matH (1, y) n = (1 / Real.sqrt ((n : ℝ) + 1)) • (Dseq n : Mat n)
    have hmat : matH (1, y) n = (Dseq n : Mat n) := by
      simp only [matH, Set.Icc.coe_one]
      rw [if_neg (by norm_num)]
      have : (2 - 2 * (1 : ℝ)) • matrixAt (f y).1 n + (2 * (1 : ℝ) - 1) • (Dseq n : Mat n) = (Dseq n : Mat n) := by
        norm_num
      rw [this]
      exact phiMap_unitary (hδ_pos n) (hδ_le_one n) (Dseq n)
    rw [hmat]
  · intro r y1 y2 hfy
    apply Subtype.ext
    apply Subtype.ext
    funext n
    change (1 / Real.sqrt ((n : ℝ) + 1)) • matH (r, y1) n = (1 / Real.sqrt ((n : ℝ) + 1)) • matH (r, y2) n
    simp only [matH, hfy]

end MasterLemma

section HomotopyReduction

lemma radial_homotopy_rel {X : Type*} [TopologicalSpace X] {k : ℕ} (hk : 0 < k) {x : X}
    (p : GenLoop (Fin k) X x) (w : X) (H : C(I × (I^(Fin k)), X))
    (h0 : ∀ y, H (0, y) = p y) (h1 : ∀ y, H (1, y) = w)
    (hdep : ∀ r y1 y2, p y1 = p y2 → H (r, y1) = H (r, y2)) :
    GenLoop.Homotopic p GenLoop.const := by
  let y_bdry : I^(Fin k) := fun _ => 0
  have hy_bdry : y_bdry ∈ Cube.boundary (Fin k) := ⟨⟨0, hk⟩, Or.inl rfl⟩
  let γ : C(I, X) := ⟨fun r => H (r, y_bdry), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hH_bdry : ∀ r (y : I^(Fin k)), y ∈ Cube.boundary (Fin k) → H (r, y) = γ r := by
    intro r y hy
    exact hdep r y y_bdry ((p.2 y hy).trans (p.2 y_bdry hy_bdry).symm)
  have hγ0 : γ 0 = x := (h0 y_bdry).trans (p.2 y_bdry hy_bdry)
  have hγ1 : γ 1 = w := h1 y_bdry
  let ρ : (Fin k → I) → ℝ := fun y =>
    Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i : Fin k => |(2 : ℝ) * Subtype.val (y i) - 1|
  have hρ_cont : Continuous ρ := by
    refine Continuous.finset_sup'_apply ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i _ => ?_
    have : Continuous (fun y : Fin k → I => |(2 : ℝ) * Subtype.val (y i) - 1|) := by fun_prop
    exact this
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := fun y =>
    le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun i : Fin k => |(2 : ℝ) * Subtype.val (y i) - 1|) (Finset.mem_univ ⟨0, hk⟩))
  have hρ_le_one : ∀ y, ρ y ≤ 1 := by
    intro y
    refine Finset.sup'_le _ _ fun i _ => ?_
    rw [abs_le]
    constructor <;> linarith [(y i).2.1, (y i).2.2]
  have hρ_eq_one_iff : ∀ y, ρ y = 1 ↔ y ∈ Cube.boundary (Fin k) := by
    intro y
    constructor
    · intro hρ1
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun i : Fin k => |(2 : ℝ) * Subtype.val (y i) - 1|)
      have habs : |(2 : ℝ) * Subtype.val (y i) - 1| = 1 := hi.symm.trans hρ1
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with hpos | hneg
      · refine ⟨i, Or.inr (Subtype.ext ?_)⟩; simp only [Set.Icc.coe_one]; linarith
      · refine ⟨i, Or.inl (Subtype.ext ?_)⟩; simp only [Set.Icc.coe_zero]; linarith
    · rintro ⟨i, hi | hi⟩
      · apply le_antisymm (hρ_le_one y)
        have hle := Finset.le_sup' (f := fun j : Fin k => |(2 : ℝ) * Subtype.val (y j) - 1|) (Finset.mem_univ i)
        rw [hi] at hle; norm_num at hle; exact hle
      · apply le_antisymm (hρ_le_one y)
        have hle := Finset.le_sup' (f := fun j : Fin k => |(2 : ℝ) * Subtype.val (y j) - 1|) (Finset.mem_univ i)
        rw [hi] at hle; norm_num at hle; exact hle
  let scale : ℝ → (Fin k → I) → (Fin k → I) := fun t y i =>
    ⟨max 0 (min 1 (1 / 2 + ((y i : ℝ) - 1 / 2) / (1 - t))), by
      constructor
      · exact le_max_left _ _
      · exact max_le zero_le_one (min_le_left _ _)⟩
  let toI : ℝ → I := fun u => ⟨max 0 (min 1 u), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have htoI_cont : Continuous toI := Continuous.subtype_mk (by fun_prop) _
  let G1_fun : I × (I^(Fin k)) → X := fun q =>
    if ρ q.2 < 1 - (q.1 : ℝ) then H (q.1, scale (q.1 : ℝ) q.2)
    else γ (toI (1 - ρ q.2))
  have hG1_cont : Continuous G1_fun := by
    rw [continuous_iff_continuousAt]
    intro q0
    by_cases hlt : ρ q0.2 < 1 - (q0.1 : ℝ)
    · have hopen : IsOpen {q : I × (I^(Fin k)) | ρ q.2 < 1 - (q.1 : ℝ)} :=
        isOpen_lt (hρ_cont.comp continuous_snd) (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
      have hne : 1 - (q0.1 : ℝ) ≠ 0 := by linarith [hρ_nonneg q0.2]
      have hscale_cont : ContinuousAt (fun q : I × (I^(Fin k)) => scale (q.1 : ℝ) q.2) q0 := by
        rw [continuousAt_pi]
        intro i
        have hdiv : ContinuousAt (fun q : I × (I^(Fin k)) => ((q.2 i : ℝ) - 1 / 2) / (1 - (q.1 : ℝ))) q0 :=
          ContinuousAt.div ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub continuous_const).continuousAt
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt hne
        exact htoI_cont.continuousAt.comp (continuousAt_const.add hdiv)
      have hH_cont : ContinuousAt (fun q : I × (I^(Fin k)) => H (q.1, scale (q.1 : ℝ) q.2)) q0 :=
        H.continuous.continuousAt.comp (continuous_fst.continuousAt.prodMk hscale_cont)
      refine hH_cont.congr ?_
      filter_upwards [hopen.mem_nhds hlt] with q hq
      simp only [G1_fun, if_pos hq]
    · push Not at hlt
      rcases lt_or_eq_of_le hlt with hgt | heq
      · have hopen : IsOpen {q : I × (I^(Fin k)) | 1 - (q.1 : ℝ) < ρ q.2} :=
          isOpen_lt (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) (hρ_cont.comp continuous_snd)
        have hγ_cont : ContinuousAt (fun q : I × (I^(Fin k)) => γ (toI (1 - ρ q.2))) q0 :=
          (γ.continuous.comp (htoI_cont.comp (continuous_const.sub (hρ_cont.comp continuous_snd)))).continuousAt
        refine hγ_cont.congr ?_
        filter_upwards [hopen.mem_nhds hgt] with q hq
        simp only [G1_fun, if_neg (not_lt.mpr hq.le)]
      · -- Boundary case: ρ q0.2 = 1 - q0.1
        by_cases ht1 : (q0.1 : ℝ) = 1
        · -- q0.1 = 1 and ρ q0.2 = 0, so G1_fun q0 = γ 1 = w
          have hρ0 : ρ q0.2 = 0 := by linarith
          have hval0 : G1_fun q0 = w := by
            simp only [G1_fun, if_neg (not_lt.mpr heq.le), hρ0, sub_zero]
            have htoI1 : toI 1 = 1 := by ext; simp [toI]
            rw [htoI1, hγ1]
          rw [ContinuousAt, hval0, tendsto_nhds]
          intro V hV hwV
          have hopenH : IsOpen (H ⁻¹' V) := hV.preimage H.continuous
          have hslice : ({(1 : I)} ×ˢ (Set.univ : Set (I^(Fin k)))) ⊆ H ⁻¹' V := by
            rintro ⟨t, y⟩ ⟨ht, _⟩
            rw [Set.mem_singleton_iff] at ht; subst ht
            change H (1, y) ∈ V
            rw [h1 y]; exact hwV
          obtain ⟨U_t, V_y, hU_t_open, _, h1Ut, hunivVy, hU_sub⟩ :=
            generalized_tube_lemma isCompact_singleton isCompact_univ hopenH hslice
          have hU_t_mem : U_t ∈ 𝓝 (1 : I) := hU_t_open.mem_nhds (h1Ut (Set.mem_singleton 1))
          have hq0_1 : q0.1 = 1 := Subtype.ext ht1
          have hmem1 : {q : I × (I^(Fin k)) | q.1 ∈ U_t} ∈ 𝓝 q0 := by
            rw [← hq0_1] at hU_t_mem
            exact continuous_fst.continuousAt hU_t_mem
          have hγ_cont : ContinuousAt (fun q : I × (I^(Fin k)) => γ (toI (1 - ρ q.2))) q0 :=
            (γ.continuous.comp (htoI_cont.comp (continuous_const.sub (hρ_cont.comp continuous_snd)))).continuousAt
          have hmem2 : {q : I × (I^(Fin k)) | γ (toI (1 - ρ q.2)) ∈ V} ∈ 𝓝 q0 := by
            have hγq0 : γ (toI (1 - ρ q0.2)) = w := by
              rw [hρ0, sub_zero, show toI 1 = 1 by apply Subtype.ext; simp [toI], hγ1]
            have hγV : γ (toI (1 - ρ q0.2)) ∈ V := by rw [hγq0]; exact hwV
            exact hγ_cont (hV.mem_nhds hγV)
          filter_upwards [Filter.inter_mem hmem1 hmem2] with q ⟨hq1, hq2⟩
          change (if ρ q.2 < 1 - (q.1 : ℝ) then H (q.1, scale (q.1 : ℝ) q.2) else γ (toI (1 - ρ q.2))) ∈ V
          split_ifs
          · exact hU_sub ⟨hq1, hunivVy (Set.mem_univ _)⟩
          · exact hq2
        · -- q0.1 < 1, so scale is continuous at q0 AND scale(q0.1, q0.2) ∈ boundary!
          have hne : 1 - (q0.1 : ℝ) ≠ 0 := by
            intro h0; exact ht1 (by linarith)
          have hscale_cont : ContinuousAt (fun q : I × (I^(Fin k)) => scale (q.1 : ℝ) q.2) q0 := by
            rw [continuousAt_pi]
            intro i
            have hdiv : ContinuousAt (fun q : I × (I^(Fin k)) => ((q.2 i : ℝ) - 1 / 2) / (1 - (q.1 : ℝ))) q0 :=
              ContinuousAt.div ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub continuous_const).continuousAt
                (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt hne
            exact htoI_cont.continuousAt.comp (continuousAt_const.add hdiv)
          have hH_cont : ContinuousAt (fun q : I × (I^(Fin k)) => H (q.1, scale (q.1 : ℝ) q.2)) q0 :=
            H.continuous.continuousAt.comp (continuous_fst.continuousAt.prodMk hscale_cont)
          have hγ_cont : ContinuousAt (fun q : I × (I^(Fin k)) => γ (toI (1 - ρ q.2))) q0 :=
            (γ.continuous.comp (htoI_cont.comp (continuous_const.sub (hρ_cont.comp continuous_snd)))).continuousAt
          have hmatch : H (q0.1, scale (q0.1 : ℝ) q0.2) = γ (toI (1 - ρ q0.2)) := by
            have htoI_eq : toI (1 - ρ q0.2) = q0.1 := by
              ext; simp only [toI, ← heq, sub_sub_cancel]
              rw [min_eq_right q0.1.2.2, max_eq_right q0.1.2.1]
            rw [htoI_eq]
            apply hH_bdry
            rw [← hρ_eq_one_iff]
            apply le_antisymm (hρ_le_one _)
            obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
              (fun i : Fin k => |(2 : ℝ) * Subtype.val (q0.2 i) - 1|)
            have hle := Finset.le_sup' (f := fun j : Fin k => |(2 : ℝ) * Subtype.val (scale (q0.1 : ℝ) q0.2 j) - 1|) (Finset.mem_univ i)
            have hpos : 0 < 1 - (q0.1 : ℝ) := lt_of_le_of_ne (by linarith [q0.1.2.2]) (Ne.symm hne)
            have habs : |(2 : ℝ) * Subtype.val (q0.2 i) - 1| = 1 - (q0.1 : ℝ) := by linarith
            have hsc : |(2 : ℝ) * Subtype.val (scale (q0.1 : ℝ) q0.2 i) - 1| = 1 := by
              rcases abs_eq hpos.le |>.mp habs with h1' | h2'
              · have hval : 1 / 2 + ((q0.2 i : ℝ) - 1 / 2) / (1 - (q0.1 : ℝ)) = 1 := by
                  have : (q0.2 i : ℝ) - 1 / 2 = (1 - (q0.1 : ℝ)) / 2 := by linarith
                  rw [this]; field_simp [hne]; ring
                dsimp only [scale]; rw [hval]; norm_num
              · have hval : 1 / 2 + ((q0.2 i : ℝ) - 1 / 2) / (1 - (q0.1 : ℝ)) = 0 := by
                  have : (q0.2 i : ℝ) - 1 / 2 = -(1 - (q0.1 : ℝ)) / 2 := by linarith
                  rw [this]; field_simp [hne]; ring
                dsimp only [scale]; rw [hval]; norm_num
            linarith
          rw [ContinuousAt, tendsto_nhds]
          intro V hV hG0
          have hG0' : G1_fun q0 = γ (toI (1 - ρ q0.2)) := by simp [G1_fun, if_neg (not_lt.mpr heq.le)]
          rw [hG0'] at hG0
          have hG0H : H (q0.1, scale (q0.1 : ℝ) q0.2) ∈ V := by rw [hmatch]; exact hG0
          have hmem1 := hH_cont (hV.mem_nhds hG0H)
          have hmem2 := hγ_cont (hV.mem_nhds hG0)
          filter_upwards [Filter.inter_mem hmem1 hmem2] with q ⟨hq1, hq2⟩
          change (if ρ q.2 < 1 - (q.1 : ℝ) then H (q.1, scale (q.1 : ℝ) q.2) else γ (toI (1 - ρ q.2))) ∈ V
          split_ifs
          · exact hq1
          · exact hq2
  -- Midpoint generalized loop q_mid(y) = γ(toI(1 - ρ(y)))
  let q_mid : GenLoop (Fin k) X x :=
    ⟨⟨fun y => γ (toI (1 - ρ y)), γ.continuous.comp (htoI_cont.comp (continuous_const.sub hρ_cont))⟩,
      fun y hy => by
        have hρ1 : ρ y = 1 := (hρ_eq_one_iff y).mpr hy
        simp only [ContinuousMap.coe_mk, hρ1, sub_self]
        have : toI 0 = 0 := by ext; simp [toI]
        rw [this, hγ0]⟩
  have hhom1 : GenLoop.Homotopic p q_mid := by
    refine ⟨{
      toFun := G1_fun
      continuous_toFun := hG1_cont
      map_zero_left := fun y => by
        dsimp only [G1_fun]
        simp only [Set.Icc.coe_zero, sub_zero]
        by_cases hlt : ρ y < 1
        · rw [if_pos hlt]
          have hsc : scale 0 y = y := by
            funext i; apply Subtype.ext
            change max 0 (min 1 (1 / 2 + ((y i : ℝ) - 1 / 2) / (1 - 0))) = (y i : ℝ)
            rw [sub_zero, div_one, add_sub_cancel, min_eq_right (y i).2.2, max_eq_right (y i).2.1]
          rw [hsc, h0 y]; rfl
        · rw [if_neg hlt]
          have hρ1 : ρ y = 1 := le_antisymm (hρ_le_one y) (not_lt.mp hlt)
          have hy : y ∈ Cube.boundary (Fin k) := (hρ_eq_one_iff y).mp hρ1
          rw [hρ1, sub_self, show toI 0 = 0 by apply Subtype.ext; simp [toI], hγ0]
          exact (p.2 y hy).symm
      map_one_left := fun y => by
        dsimp only [G1_fun]
        simp only [Set.Icc.coe_one, sub_self]
        rw [if_neg (not_lt.mpr (hρ_nonneg y))]
        rfl
      prop' := fun t y hy => by
        have hρ1 : ρ y = 1 := (hρ_eq_one_iff y).mpr hy
        change (if ρ y < 1 - (t : ℝ) then H (t, scale (t : ℝ) y) else γ (toI (1 - ρ y))) = p y
        rw [if_neg (by linarith [t.2.1]), hρ1, sub_self, show toI 0 = 0 by apply Subtype.ext; simp [toI], hγ0]
        exact (p.2 y hy).symm
    }⟩
  have hhom2 : GenLoop.Homotopic q_mid GenLoop.const := by
    refine ⟨{
      toFun := fun q => γ (toI ((1 - (q.1 : ℝ)) * (1 - ρ q.2)))
      continuous_toFun := γ.continuous.comp (htoI_cont.comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.sub (hρ_cont.comp continuous_snd))))
      map_zero_left := fun y => by simp [q_mid]
      map_one_left := fun y => by
        simp only [Set.Icc.coe_one, sub_self, zero_mul]
        rw [show toI 0 = 0 by apply Subtype.ext; simp [toI], hγ0]
        rfl
      prop' := fun t y hy => by
        have hρ1 : ρ y = 1 := (hρ_eq_one_iff y).mpr hy
        change γ (toI ((1 - (t : ℝ)) * (1 - ρ y))) = q_mid y
        simp only [hρ1, sub_self, mul_zero]
        rw [show toI 0 = 0 by apply Subtype.ext; simp [toI], hγ0]
        exact (q_mid.2 y hy).symm
    }⟩
  exact hhom1.trans hhom2

end HomotopyReduction

lemma nonempty_au : Nonempty ApproximatelyUnitarySequences := by
  let xSeq : MatrixSequences := mkSeq (fun n => (1 : Mat n)) (fun n v => by rw [toEuclideanLin_one_apply])
  refine ⟨⟨xSeq, fun n => by rw [matrixAt_mkSeq]; intro v; rw [toEuclideanLin_one_apply], ?_, ?_⟩⟩
  · have h0 : (fun n => ‖(matrixAt xSeq n)ᴴ * matrixAt xSeq n - 1‖ / Real.sqrt ((n : ℝ) + 1)) = fun _ => 0 := by
      ext n; rw [matrixAt_mkSeq]; simp
    rw [h0]; exact tendsto_const_nhds
  · have h0 : (fun n => ‖matrixAt xSeq n * (matrixAt xSeq n)ᴴ - 1‖ / Real.sqrt ((n : ℝ) + 1)) = fun _ => 0 := by
      ext n; rw [matrixAt_mkSeq]; simp
    rw [h0]; exact tendsto_const_nhds

lemma subsingleton_pi (x : ApproximatelyUnitarySequences) (k : ℕ) :
    Subsingleton (HomotopyGroup.Pi k ApproximatelyUnitarySequences x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [(HomotopyGroup.pi0EquivZerothHomotopy (X := ApproximatelyUnitarySequences) (x := x)).subsingleton_congr]
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with
    | h x1 =>
      induction b using Quotient.inductionOn with
      | h x2 =>
        apply Quotient.sound
        let f : C(Bool, ApproximatelyUnitarySequences) :=
          ⟨fun b => if b then x2 else x1, continuous_of_discreteTopology⟩
        obtain ⟨w, H, h0, h1, _⟩ := master_contraction f
        have hp1 : Path x1 w :=
          { toFun := fun t => H (t, false)
            continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
            source' := h0 false
            target' := h1 false }
        have hp2 : Path x2 w :=
          { toFun := fun t => H (t, true)
            continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
            source' := h0 true
            target' := h1 true }
        exact ⟨hp1.trans hp2.symm⟩
  · refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        have hp : GenLoop.Homotopic p GenLoop.const := by
          obtain ⟨w, H, h0, h1, hdep⟩ := master_contraction p.1
          exact radial_homotopy_rel hk p w H h0 h1 hdep
        have hq : GenLoop.Homotopic q GenLoop.const := by
          obtain ⟨w, H, h0, h1, hdep⟩ := master_contraction q.1
          exact radial_homotopy_rel hk q w H h0 h1 hdep
        exact Quotient.sound (hp.trans hq.symm)

end OMA.P_mo_507478

theorem OMA.solution : type_of% @OMA.S_mo_507478.main :=
  ⟨OMA.P_mo_507478.nonempty_au, OMA.P_mo_507478.subsingleton_pi⟩


