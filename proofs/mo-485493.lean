import OMAStatements.S_mo_485493
import Mathlib
open OMA.S_mo_485493
theorem OMA.solution : type_of% @OMA.S_mo_485493.main := by
  rintro H ⟨C, hC, hc⟩
  have G (a : GaussianInt) (ha : a ≠ 0) : 1 ≤ ‖(a : ℂ)‖ := by
    have := Int.cast_one_le_of_pos (R := ℝ) (GaussianInt.norm_pos.2 ha)
    rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (a : ℂ)]
  obtain ⟨B, hB⟩ := (hC.image (by fun_prop : Continuous fun p : S × V => ‖p.1.val 0 0‖ + ‖p.1.val 1 0‖)).bddAbove
  have ht : 0 < |B| + 1 := by positivity
  obtain ⟨y, hy, d, u, he, -⟩ := hc (⟨!![((|B| + 1 : ℝ) : ℂ), 0; 0, ((|B| + 1 : ℝ) : ℂ)⁻¹], by simp [Matrix.det_fin_two]; exact mul_inv_cancel₀ (by norm_cast; exact ht.ne')⟩, 0)
  have hb := hB ⟨y, hy, rfl⟩
  simp [he, Matrix.mul_apply, Fin.sum_univ_two, mat] at hb
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg ht.le] at hb
  have h0 := norm_nonneg (d.val.val 0 0 : ℂ)
  have h1 := norm_nonneg (d.val.val 1 0 : ℂ)
  have := le_abs_self B
  by_cases h : d.val.val 0 0 = 0
  · have : d.val.val 1 0 ≠ 0 := fun h' => by have := d.val.det_coe; rw [Matrix.det_fin_two, h, h'] at this; simp at this
    nlinarith [mul_le_mul_of_nonneg_right (G _ this) ht.le, mul_nonneg h0 ht.le]
  · nlinarith [mul_le_mul_of_nonneg_right (G _ h) ht.le, mul_nonneg h1 ht.le]
