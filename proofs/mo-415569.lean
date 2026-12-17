import OMAStatements.S_mo_415569

namespace Mo415569Proof

open Matrix Real
open scoped MatrixOrder
open OMA.S_mo_415569

/-! ### Step 1: Cofactor and polarization congruence equivariance -/

private lemma cof_eq_det_smul_inv {A : Matrix (Fin 3) (Fin 3) ℝ} (hdet : A.det ≠ 0) (hsymm : Aᵀ = A) :
    cof A = A.det • A⁻¹ := by
  unfold cof
  have h1 : A.adjugate = A.det • A⁻¹ := by
    have hmul : A * A.adjugate = A.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := Matrix.mul_adjugate A
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
    calc A.adjugate = 1 * A.adjugate := (Matrix.one_mul _).symm
      _ = (A⁻¹ * A) * A.adjugate := by rw [hinv]
      _ = A⁻¹ * (A * A.adjugate) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ * (A.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [hmul]
      _ = A.det • A⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [h1, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, hsymm]

private lemma cof_congr {P X : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.det ≠ 0) (hX : X.det ≠ 0)
    (hXsymm : Xᵀ = X) :
    cof (Pᵀ * X * P) = P.adjugate * cof X * P.adjugateᵀ := by
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hPtunit : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hPunit
  have hXunit : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have hdet : (Pᵀ * X * P).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hP hX) hP
  have hsymm : (Pᵀ * X * P)ᵀ = Pᵀ * X * P := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hXsymm, Matrix.mul_assoc]
  rw [cof_eq_det_smul_inv hdet hsymm, cof_eq_det_smul_inv hX hXsymm]
  have hPadj : P.adjugate = P.det • P⁻¹ := by
    have hmul : P * P.adjugate = P.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := Matrix.mul_adjugate P
    have hinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPunit
    calc P.adjugate = 1 * P.adjugate := (Matrix.one_mul _).symm
      _ = (P⁻¹ * P) * P.adjugate := by rw [hinv]
      _ = P⁻¹ * (P * P.adjugate) := Matrix.mul_assoc _ _ _
      _ = P⁻¹ * (P.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [hmul]
      _ = P.det • P⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [hPadj, Matrix.transpose_smul, Matrix.transpose_nonsing_inv,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  congr 1
  ring

private lemma cofPolar_congr {P A B : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.det ≠ 0)
    (hA : A.PosDef) (hB : B.PosDef) :
    cofPolar (Pᵀ * A * P) (Pᵀ * B * P) = P.adjugate * cofPolar A B * P.adjugateᵀ := by
  unfold cofPolar
  have hadd : Pᵀ * A * P + Pᵀ * B * P = Pᵀ * (A + B) * P := by
    rw [Matrix.mul_add, Matrix.add_mul]
  have hAB : (A + B).PosDef := hA.add hB
  rw [hadd, cof_congr hP hAB.det_pos.ne' hAB.isHermitian.eq,
    cof_congr hP hA.det_pos.ne' hA.isHermitian.eq,
    cof_congr hP hB.det_pos.ne' hB.isHermitian.eq]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

private lemma cof_posDef {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) : (cof A).PosDef := by
  rw [cof_eq_det_smul_inv hA.det_pos.ne' hA.isHermitian.eq]
  exact hA.inv.smul hA.det_pos

/-! ### Step 2: Congruence invariance of the geometric mean `geomMean` -/

private lemma posDef_sqrt {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.PosDef) :
    (CFC.sqrt Y).PosDef := by
  have hY_nn : (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ Y := hY.posSemidef.nonneg
  have hS_nn : (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ CFC.sqrt Y := CFC.sqrt_nonneg Y
  have hS_psd : (CFC.sqrt Y).PosSemidef := Matrix.nonneg_iff_posSemidef.mp hS_nn
  have hS_sq : CFC.sqrt Y * CFC.sqrt Y = Y := CFC.sqrt_mul_sqrt_self Y hY_nn
  refine hS_psd.posDef_iff_isUnit.mpr ?_
  have hdet_sq : (CFC.sqrt Y).det * (CFC.sqrt Y).det = Y.det := by
    rw [← Matrix.det_mul, hS_sq]
  have hdet_ne : (CFC.sqrt Y).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet_sq
    exact hY.det_pos.ne' hdet_sq.symm
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)

private lemma posDef_congr_of_det_ne_zero {Q X : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.det ≠ 0) (hX : X.PosDef) : (Q * X * Qᵀ).PosDef := by
  have h1 : Q * X * Qᵀ = Q * X * Qᴴ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h1]
  refine hX.mul_mul_conjTranspose_same (fun v w hvw => ?_)
  have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  have hmul : (v ᵥ* Q) ᵥ* Q⁻¹ = (w ᵥ* Q) ᵥ* Q⁻¹ := congr_arg (· ᵥ* Q⁻¹) hvw
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv Q hQunit] using hmul

private lemma geomMean_posDef_and_riccati {X Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    (geomMean X Y).PosDef ∧ geomMean X Y * Y⁻¹ * geomMean X Y = X := by
  set S := CFC.sqrt Y
  have hS : S.PosDef := posDef_sqrt hY
  have hS_sq : S * S = Y := CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hS_symm : Sᵀ = S := hS.isHermitian.eq
  have hSinv_symm : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_symm]
  have hSinv_det : S⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hS.det_pos.ne'
  have hM_pd : (S⁻¹ * X * S⁻¹).PosDef := by
    have h1 : S⁻¹ * X * S⁻¹ = S⁻¹ * X * S⁻¹ᵀ := by rw [hSinv_symm]
    rw [h1]
    exact posDef_congr_of_det_ne_zero hSinv_det hX
  set T := CFC.sqrt (S⁻¹ * X * S⁻¹)
  have hT : T.PosDef := posDef_sqrt hM_pd
  have hT_sq : T * T = S⁻¹ * X * S⁻¹ := CFC.sqrt_mul_sqrt_self _ hM_pd.posSemidef.nonneg
  have hgm_eq : geomMean X Y = S * T * S := rfl
  have hgm_pd : (geomMean X Y).PosDef := by
    rw [hgm_eq]
    have h1 : S * T * S = S * T * Sᵀ := by rw [hS_symm]
    rw [h1]
    exact posDef_congr_of_det_ne_zero hS.det_pos.ne' hT
  refine ⟨hgm_pd, ?_⟩
  have hYinv : Y⁻¹ = S⁻¹ * S⁻¹ := by
    rw [← hS_sq, Matrix.mul_inv_rev]
  rw [hgm_eq, hYinv]
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  calc S * T * S * (S⁻¹ * S⁻¹) * (S * T * S)
      = S * T * (S * S⁻¹) * (S⁻¹ * S) * T * S := by simp only [Matrix.mul_assoc]
    _ = S * (T * T) * S := by rw [hSSinv, hSinvS]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = S * (S⁻¹ * X * S⁻¹) * S := by rw [hT_sq]
    _ = (S * S⁻¹) * X * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]

private lemma geomMean_congr {Q X Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.det ≠ 0) (hX : X.PosDef) (hY : Y.PosDef) :
    geomMean (Q * X * Qᵀ) (Q * Y * Qᵀ) = Q * geomMean X Y * Qᵀ := by
  have hX' : (Q * X * Qᵀ).PosDef := posDef_congr_of_det_ne_zero hQ hX
  have hY' : (Q * Y * Qᵀ).PosDef := posDef_congr_of_det_ne_zero hQ hY
  obtain ⟨hG_pd, hG_ricc⟩ := geomMean_posDef_and_riccati hX hY
  set M := Q * geomMean X Y * Qᵀ
  have hM_pd : M.PosDef := posDef_congr_of_det_ne_zero hQ hG_pd
  have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  have hQtunit : IsUnit Qᵀ.det := by rw [Matrix.det_transpose]; exact hQunit
  have hYunit : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY.det_pos.ne'
  have hY'inv : (Q * Y * Qᵀ)⁻¹ = Qᵀ⁻¹ * Y⁻¹ * Q⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hM_ricc : M * (Q * Y * Qᵀ)⁻¹ * M = Q * X * Qᵀ := by
    rw [hY'inv]
    have h1 : Qᵀ * Qᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Qᵀ hQtunit
    have h2 : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQunit
    calc (Q * geomMean X Y * Qᵀ) * (Qᵀ⁻¹ * Y⁻¹ * Q⁻¹) * (Q * geomMean X Y * Qᵀ)
        = Q * geomMean X Y * (Qᵀ * Qᵀ⁻¹) * Y⁻¹ * (Q⁻¹ * Q) * geomMean X Y * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Q * (geomMean X Y * Y⁻¹ * geomMean X Y) * Qᵀ := by
          rw [h1, h2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Q * X * Qᵀ := by rw [hG_ricc]
  set S' := CFC.sqrt (Q * Y * Qᵀ)
  have hS' : S'.PosDef := posDef_sqrt hY'
  have hS'_sq : S' * S' = Q * Y * Qᵀ := CFC.sqrt_mul_sqrt_self _ hY'.posSemidef.nonneg
  have hS'_unit : IsUnit S'.det := isUnit_iff_ne_zero.mpr hS'.det_pos.ne'
  have hS'_symm : S'ᵀ = S' := hS'.isHermitian.eq
  have hS'inv_symm : S'⁻¹ᵀ = S'⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS'_symm]
  have hS'inv_det : S'⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hS'.det_pos.ne'
  have hK_pd : (S'⁻¹ * M * S'⁻¹).PosDef := by
    have h1 : S'⁻¹ * M * S'⁻¹ = S'⁻¹ * M * S'⁻¹ᵀ := by rw [hS'inv_symm]
    rw [h1]
    exact posDef_congr_of_det_ne_zero hS'inv_det hM_pd
  have hK_sq : (S'⁻¹ * M * S'⁻¹) * (S'⁻¹ * M * S'⁻¹) = S'⁻¹ * (Q * X * Qᵀ) * S'⁻¹ := by
    have hY'inv2 : (Q * Y * Qᵀ)⁻¹ = S'⁻¹ * S'⁻¹ := by
      rw [← hS'_sq, Matrix.mul_inv_rev]
    calc (S'⁻¹ * M * S'⁻¹) * (S'⁻¹ * M * S'⁻¹)
        = S'⁻¹ * (M * (S'⁻¹ * S'⁻¹) * M) * S'⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S'⁻¹ * (M * (Q * Y * Qᵀ)⁻¹ * M) * S'⁻¹ := by rw [← hY'inv2]
      _ = S'⁻¹ * (Q * X * Qᵀ) * S'⁻¹ := by rw [hM_ricc]
  have hsqrt_eq : CFC.sqrt (S'⁻¹ * (Q * X * Qᵀ) * S'⁻¹) = S'⁻¹ * M * S'⁻¹ := by
    rw [← hK_sq]
    exact CFC.sqrt_mul_self (S'⁻¹ * M * S'⁻¹) hK_pd.posSemidef.nonneg
  unfold geomMean
  change S' * CFC.sqrt (S'⁻¹ * (Q * X * Qᵀ) * S'⁻¹) * S' = M
  rw [hsqrt_eq]
  have hSSinv : S' * S'⁻¹ = 1 := Matrix.mul_nonsing_inv S' hS'_unit
  have hSinvS : S'⁻¹ * S' = 1 := Matrix.nonsing_inv_mul S' hS'_unit
  calc S' * (S'⁻¹ * M * S'⁻¹) * S'
      = (S' * S'⁻¹) * M * (S'⁻¹ * S') := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]

/-! ### Step 3: Diagonal case (pure AM-GM) -/

private lemma cof_diagonal (d : Fin 3 → ℝ) :
    cof (Matrix.diagonal d) =
      Matrix.diagonal ![d 1 * d 2, d 0 * d 2, d 0 * d 1] := by
  ext i j
  unfold cof
  fin_cases i <;> fin_cases j <;> simp
  · rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide]; simp
  · rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide]; simp
  · rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]; simp

private lemma geomMean_diagonal_one (c : Fin 3 → ℝ) (hc : ∀ i, 0 ≤ c i) :
    geomMean (Matrix.diagonal c) (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun i => √(c i)) := by
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := CFC.sqrt_one
  unfold geomMean
  rw [hsqrt1, inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have hsq : Matrix.diagonal (fun i => √(c i)) * Matrix.diagonal (fun i => √(c i)) =
      Matrix.diagonal c := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hc i)
  have hnn : (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ Matrix.diagonal (fun i => √(c i)) :=
    (Matrix.PosSemidef.diagonal (fun i => Real.sqrt_nonneg (c i))).nonneg
  rw [← hsq]
  exact CFC.sqrt_mul_self _ hnn

private lemma diagonal_case (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i) :
    geomMean (cof (Matrix.diagonal d)) (cof (1 : Matrix (Fin 3) (Fin 3) ℝ)) ≤
      cofPolar (Matrix.diagonal d) 1 := by
  have hcof1 : cof (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![1, 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h1, cof_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hadd : Matrix.diagonal d + (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun i => d i + 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcofD : cof (Matrix.diagonal d) = Matrix.diagonal ![d 1 * d 2, d 0 * d 2, d 0 * d 1] :=
    cof_diagonal d
  have hcofD1 : cof (Matrix.diagonal d + 1) =
      Matrix.diagonal ![(d 1 + 1) * (d 2 + 1), (d 0 + 1) * (d 2 + 1), (d 0 + 1) * (d 1 + 1)] := by
    rw [hadd, cof_diagonal]
  have hnn_c : ∀ i : Fin 3, 0 ≤ (![d 1 * d 2, d 0 * d 2, d 0 * d 1] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [mul_nonneg (hd _).le (hd _).le]
  rw [hcof1, hcofD, geomMean_diagonal_one _ hnn_c]
  have hpol : cofPolar (Matrix.diagonal d) 1 =
      Matrix.diagonal ![(d 1 + d 2) / 2, (d 0 + d 2) / 2, (d 0 + d 1) / 2] := by
    unfold cofPolar
    rw [hcofD1, hcofD, hcof1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hpol]
  rw [Matrix.le_iff]
  have hsub : Matrix.diagonal ![(d 1 + d 2) / 2, (d 0 + d 2) / 2, (d 0 + d 1) / 2] -
      Matrix.diagonal (fun i => √((![d 1 * d 2, d 0 * d 2, d 0 * d 1] : Fin 3 → ℝ) i)) =
      Matrix.diagonal ![
        (d 1 + d 2) / 2 - √(d 1 * d 2),
        (d 0 + d 2) / 2 - √(d 0 * d 2),
        (d 0 + d 1) / 2 - √(d 0 * d 1)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hsub]
  refine Matrix.PosSemidef.diagonal (fun i => ?_)
  have hamgm : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ (x + y) / 2 - √(x * y) := by
    intro x y hx hy
    have hsq : 0 ≤ (√x - √y) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, mul_assoc, ← Real.sqrt_mul hx.le] at hsq
    linarith
  fin_cases i
  · exact hamgm (d 1) (d 2) (hd 1) (hd 2)
  · exact hamgm (d 0) (d 2) (hd 0) (hd 2)
  · exact hamgm (d 0) (d 1) (hd 0) (hd 1)

/-! ### Step 4: Simultaneous diagonalization and main theorem -/

private lemma main_proof :
    ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, A.PosDef → B.PosDef →
      geomMean (cof A) (cof B) ≤ cofPolar A B := by
  intro A B hA hB
  set S := CFC.sqrt B
  have hS : S.PosDef := posDef_sqrt hB
  have hS_sq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hS_symm : Sᵀ = S := hS.isHermitian.eq
  have hSinv_symm : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_symm]
  have hSinv_det : S⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hS.det_pos.ne'
  set M := S⁻¹ * A * S⁻¹
  have hM_pd : M.PosDef := by
    have h1 : M = S⁻¹ * A * S⁻¹ᵀ := by rw [hSinv_symm]
    rw [h1]
    exact posDef_congr_of_det_ne_zero hSinv_det hA
  have hM_herm : M.IsHermitian := hM_pd.isHermitian
  -- Spectral theorem for M: M = U * diagonal d * Uᵀ with U orthogonal
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hM_herm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  set d : Fin 3 → ℝ := hM_herm.eigenvalues
  have hU_star : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU_mul_Ut : U * Uᵀ = 1 := by
    rw [← hU_star]
    exact Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
  have hUt_mul_U : Uᵀ * U = 1 := by
    rw [← hU_star]
    exact Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
  have hM_spec : M = U * Matrix.diagonal d * Uᵀ := by
    rw [← hU_star]
    have h := hM_herm.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply] using h
  have hd_pos : ∀ i : Fin 3, 0 < d i := hM_pd.eigenvalues_pos
  -- Set P = S⁻¹ * U; then Pᵀ * B * P = 1 and Pᵀ * A * P = diagonal d
  set P : Matrix (Fin 3) (Fin 3) ℝ := S⁻¹ * U
  have hP_B : Pᵀ * B * P = 1 := by
    have hSSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
    have hSinvS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
    calc (S⁻¹ * U)ᵀ * B * (S⁻¹ * U)
        = Uᵀ * S⁻¹ᵀ * (S * S) * S⁻¹ * U := by rw [Matrix.transpose_mul, ← hS_sq]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * (S⁻¹ * S) * (S * S⁻¹) * U := by rw [hSinv_symm]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hSSinv, hSinvS]; simp only [Matrix.mul_one]
      _ = 1 := hUt_mul_U
  have hP_A : Pᵀ * A * P = Matrix.diagonal d := by
    calc (S⁻¹ * U)ᵀ * A * (S⁻¹ * U)
        = Uᵀ * (S⁻¹ * A * S⁻¹) * U := by rw [Matrix.transpose_mul, hSinv_symm]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U := by rw [← hM_spec]
      _ = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hUt_mul_U, Matrix.one_mul, Matrix.mul_one]
  have hU_det : U.det ≠ 0 := by
    intro h0
    have h1 : (U * Uᵀ).det = 1 := by rw [hU_mul_Ut, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    norm_num at h1
  have hP_det : P.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hSinv_det hU_det
  set Q : Matrix (Fin 3) (Fin 3) ℝ := P.adjugate
  have hQ_det : Q.det ≠ 0 := by
    have hmul : P * Q = P.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := Matrix.mul_adjugate P
    have hdet := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
    intro h0
    rw [h0, mul_zero] at hdet
    exact pow_ne_zero 3 hP_det hdet.symm
  have hdiag := diagonal_case d hd_pos
  rw [← hP_A, ← hP_B, cof_congr hP_det hA.det_pos.ne' hA.isHermitian.eq,
    cof_congr hP_det hB.det_pos.ne' hB.isHermitian.eq, cofPolar_congr hP_det hA hB,
    geomMean_congr hQ_det (cof_posDef hA) (cof_posDef hB)] at hdiag
  -- Cancel congruence by Q on both sides of the Loewner inequality
  rw [Matrix.le_iff] at hdiag ⊢
  have hsub : Q * cofPolar A B * Qᵀ - Q * geomMean (cof A) (cof B) * Qᵀ =
      Q * (cofPolar A B - geomMean (cof A) (cof B)) * Qᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub] at hdiag
  have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_det
  have hQtunit : IsUnit Qᵀ.det := by rw [Matrix.det_transpose]; exact hQunit
  have hback : cofPolar A B - geomMean (cof A) (cof B) =
      Q⁻¹ * (Q * (cofPolar A B - geomMean (cof A) (cof B)) * Qᵀ) * Q⁻¹ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
    have h1 : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQunit
    have h2 : Qᵀ * Qᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Qᵀ hQtunit
    calc cofPolar A B - geomMean (cof A) (cof B)
        = (Q⁻¹ * Q) * (cofPolar A B - geomMean (cof A) (cof B)) * (Qᵀ * Qᵀ⁻¹) := by
          rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      _ = Q⁻¹ * (Q * (cofPolar A B - geomMean (cof A) (cof B)) * Qᵀ) * Qᵀ⁻¹ := by
          simp only [Matrix.mul_assoc]
  rw [hback]
  exact hdiag.mul_mul_conjTranspose_same Q⁻¹

end Mo415569Proof

theorem OMA.solution : type_of% @OMA.S_mo_415569.main :=
  Mo415569Proof.main_proof
