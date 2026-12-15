import OMAStatements.S_mo_339573

open scoped ComplexOrder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339573.main) := by
  intro h
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  let S : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hD : D.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.conjTranspose]
  have hS : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun x hx => ?_⟩
    rw [Matrix.one_mulVec, Complex.lt_def]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im]
    refine ⟨?_, by ring⟩
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hx
      ext i
      fin_cases i <;> [exact h0.1; exact h0.2]
    rcases hne with h0 | h1
    · have : 0 < (x 0).re * (x 0).re + (x 0).im * (x 0).im := by
        by_contra hle
        apply h0
        apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
      nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
    · have : 0 < (x 1).re * (x 1).re + (x 1).im * (x 1).im := by
        by_contra hle
        apply h1
        apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
      nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
  have hsq : S * S = D * D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, S, Matrix.mul_apply]
  have heq := h 2 (by omega) D S hD hS hsq
  let A : Matrix (Fin 2) (Fin 2) ℂ := S + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let B : Matrix (Fin 2) (Fin 2) ℂ := D + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hA_det : A.det = (1 + Complex.I) * (1 + Complex.I) := by
    simp [A, S, Matrix.det_fin_two]
  have hB_det : B.det = (1 + Complex.I) * (-1 + Complex.I) := by
    simp [B, D, Matrix.det_fin_two]
  have h1I : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    norm_num at this
  have hm1I : (-1 + Complex.I : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    norm_num at this
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hA_det]; exact mul_ne_zero h1I h1I)
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr (by rw [hB_det]; exact mul_ne_zero h1I hm1I)
  have hAB : A = B := by
    calc A = A * 1 := (Matrix.mul_one A).symm
      _ = A * (B⁻¹ * B) := by rw [Matrix.nonsing_inv_mul B hB_unit]
      _ = (A * A⁻¹) * B := by rw [← Matrix.mul_assoc, ← heq]
      _ = 1 * B := by rw [Matrix.mul_nonsing_inv A hA_unit]
      _ = B := Matrix.one_mul B
  have h11 : A 1 1 = B 1 1 := congrFun (congrFun hAB 1) 1
  simp [A, B, S, D] at h11
  have := congrArg Complex.re h11
  norm_num at this
