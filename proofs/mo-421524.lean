import OMAStatements.S_mo_421524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421524.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ σ hσ n A P
    have hmap_det : (P.1.map σ).det = σ P.1.det := by
      exact (RingHom.map_det σ.toRingHom P.1).symm
    have hinv_det : (P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).1.det = P.1.det⁻¹ := by
      have hmul : (P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).1.det * P.1.det = 1 := by
        rw [← Matrix.det_mul]
        have : (P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).1 * P.1 = 1 := P.inv_val
        rw [this, Matrix.det_one]
      exact eq_inv_of_mul_eq_one_left hmul
    have hdet : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).1 * A * P.1.map σ).det =
        P.1.det⁻¹ * A.det * σ P.1.det := by
      rw [Matrix.det_mul, Matrix.det_mul, hinv_det, hmap_det]
    have hPne : ‖P.1.det‖ ≠ 0 := by
      refine norm_ne_zero_iff.mpr ?_
      intro h0
      have hmul : (P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).1.det * P.1.det = 1 := by
        rw [← Matrix.det_mul, show (P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).1 * P.1 = 1 from P.inv_val, Matrix.det_one]
      rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
    refine ⟨hdet, ?_⟩
    rw [hdet, norm_mul, norm_mul, norm_inv, hσ]
    rw [mul_right_comm, inv_mul_cancel₀ hPne, one_mul]
  · let P : Matrix.GeneralLinearGroup (Fin 1) ℂ :=
      ⟨!![Complex.I], !![-Complex.I],
        by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply],
        by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]⟩
    refine ⟨ℂ, inferInstance, Complex.conjAe.toRingEquiv, fun z ↦ Complex.norm_conj z,
      !![1], P, ?_⟩
    intro heq
    have hval : (-1 : ℂ) = 1 := by
      simpa [P, Matrix.trace, Matrix.diag, Matrix.mul_apply] using heq
    norm_num at hval
  · intro K V _ _ _ σ F hF a v
    rw [hF, hF]
