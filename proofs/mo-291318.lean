import OMAStatements.S_mo_291318
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

-- Problem: Support of measure with CUE-characteristic polynomial density (MathOverflow 291318)
-- Proves that eigenvalues of unitary matrices and roots of det(1 - z • U) = 0 lie on the unit circle.

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_291318.main := by
  intro n U hU
  have heig : ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → Matrix.mulVec U v = μ • v → ‖μ‖ = 1 := by
    intro μ v hv hUv
    have hdot_eq : dotProduct (star (Matrix.mulVec U v)) (Matrix.mulVec U v) =
        dotProduct (star v) v := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
        Matrix.vecMul_one]
    have hdot_smul : dotProduct (star (μ • v)) (μ • v) = (star μ * μ) * dotProduct (star v) v := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hUv, hdot_smul] at hdot_eq
    have hv_pos : 0 < (dotProduct (star v) v).re := by
      have hne : ∃ i : Fin n, v i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext h)
      rcases hne with ⟨i₀, hi₀⟩
      have hre : (dotProduct (star v) v).re = ∑ i : Fin n, ((v i).re ^ 2 + (v i).im ^ 2) := by
        change Complex.reAddGroupHom (dotProduct (star v) v) = _
        simp only [dotProduct, map_sum, Pi.star_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ((starRingEnd ℂ) (v i) * v i).re = _
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hre]
      have hi₀_pos : 0 < (v i₀).re ^ 2 + (v i₀).im ^ 2 := by
        by_contra hle
        push Not at hle
        have h0 : (v i₀).re ^ 2 + (v i₀).im ^ 2 = 0 :=
          le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have h0' := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
        exact hi₀ (Complex.ext (sq_eq_zero_iff.mp h0'.1) (sq_eq_zero_iff.mp h0'.2))
      exact Finset.sum_pos' (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
    have hdot_ne : dotProduct (star v) v ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hv_pos
      exact lt_irrefl 0 hv_pos
    have hmul1 : star μ * μ = 1 := by
      have h1 : (star μ * μ - 1) * dotProduct (star v) v = 0 := by
        linear_combination hdot_eq
      rcases mul_eq_zero.mp h1 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hdot_ne
    have hnorm_sq : ‖μ‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hmul1
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
      rw [Complex.sq_norm, Complex.normSq_apply]
      linarith
    have hnorm_nonneg : 0 ≤ ‖μ‖ := norm_nonneg μ
    nlinarith [sq_nonneg (‖μ‖ - 1)]
  refine ⟨heig, ?_⟩
  intro z hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hz with ⟨v, hv, hMv⟩
  have hUv : Matrix.mulVec U v = z⁻¹ • v := by
    have h1 : v - z • Matrix.mulVec U v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hMv
    have h2 : z • Matrix.mulVec U v = v := (sub_eq_zero.mp h1).symm
    have h3 := congrArg (fun w : Fin n → ℂ => z⁻¹ • w) h2
    simpa [smul_smul, inv_mul_cancel₀ hz0] using h3
  have hinv_norm : ‖z⁻¹‖ = 1 := heig z⁻¹ v hv hUv
  rw [norm_inv] at hinv_norm
  exact inv_eq_one.mp hinv_norm
