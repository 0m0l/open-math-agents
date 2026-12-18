import OMAStatements.S_mo_292280
import Mathlib

/-!
The spectrum of the self-adjoint `M` is real, so `z` (with `z.im > 0`) lies in the resolvent set
and `-(resolvent M z)` inverts `M - z • 1`. With `w := P u`, commutation gives
`(M - z • 1) w = P f`, so `⟪g, u⟫ = ⟪P f, P u⟫ = ⟪M w, w⟫ - conj z * ‖w‖ ^ 2`, whose imaginary
part is `z.im * ‖w‖ ^ 2` since `⟪M w, w⟫` is real; and `w ≠ 0` because `P f ≠ 0`.
-/

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_292280.main := by
  intro H _ _ _ M P hM hPM f g hg hPf z hzim u
  have hz : z ∉ spectrum ℂ M := fun h => hzim.ne' (hM.im_eq_zero_of_mem_spectrum h)
  have hU := spectrum.notMem_iff.mp hz
  have key : (M - z • (1 : H →L[ℂ] H)) * -resolvent M z = 1 := by
    rw [mul_neg, ← neg_mul, neg_sub, ← Algebra.algebraMap_eq_smul_one]
    exact Ring.mul_inverse_cancel _ hU
  have h1 : (M - z • (1 : H →L[ℂ] H)) u = f := by
    show ((M - z • (1 : H →L[ℂ] H)) * -resolvent M z) f = f
    rw [key]
    rfl
  have hc : (M - z • (1 : H →L[ℂ] H)) * P = P * (M - z • (1 : H →L[ℂ] H)) := by
    rw [sub_mul, mul_sub, hPM.eq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hw : (M - z • (1 : H →L[ℂ] H)) (P u) = P f := by
    rw [← h1]
    exact congrArg (fun T : H →L[ℂ] H => T u) hc
  have hinner : ⟪g, u⟫_ℂ = ⟪M (P u), P u⟫_ℂ - (starRingEnd ℂ) z * ((‖P u‖ ^ 2 : ℝ) : ℂ) := by
    rw [hg, ContinuousLinearMap.adjoint_inner_left, ← hw, sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hMim : (⟪M (P u), P u⟫_ℂ).im = 0 := by
    have e : ⟪M (P u), P u⟫_ℂ = ⟪P u, M (P u)⟫_ℂ := hM.isSymmetric (P u) (P u)
    rw [e]
    exact hM.isSymmetric.im_inner_self_apply (P u)
  have him : (⟪g, u⟫_ℂ).im = z.im * ‖P u‖ ^ 2 := by
    rw [hinner, Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, hMim]
    ring
  have hw0 : P u ≠ 0 := fun h => hPf (by rw [← hw, h, map_zero])
  refine ⟨h1, him, ?_⟩
  rw [him]
  exact mul_pos hzim (pow_pos (norm_pos_iff.mpr hw0) 2)
