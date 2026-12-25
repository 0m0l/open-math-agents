import OMAStatements.S_mo_434607
import Mathlib

open OMA.S_mo_434607 in
theorem OMA.solution : type_of% @OMA.S_mo_434607.main := by
  have h : ∀ ρ, otVolDensity ρ = ρ + 1 / 2 * Real.sin (2 * ρ) := by
    grind [otVolDensity, Real.sin_two_mul, Real.sin_sq_add_cos_sq]
  refine ⟨fun x u v w => ?_, fun x u v w θ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => ((((Real.hasDerivAt_cos 0).mul_const (x j)).add ((Real.hasDerivAt_sin 0).mul_const (alphaStdVec x j))).congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun s => by fin_cases j <;> simp [hopfMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, alphaStdVec] <;> ring)⟩, fun r => ⟨h r, fun hr => by rw [h]; nlinarith [Real.sin_sq_lt_sq (x := 2 * r) (by positivity)], tendsto_nhdsWithin_congr (fun ρ (hρ : 0 < ρ) => by rw [h, Real.sinc_of_ne_zero (by positivity)]; field_simp) (((by fun_prop : Continuous fun ρ => (1 + Real.sinc (2 * ρ)) / 2).tendsto' 0 1 (by norm_num)).mono_left nhdsWithin_le_nhds), ?_, fun hr hlt => mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hr hlt)⟩⟩
  all_goals simp [dot4, alphaStdVec, alphaStd, dalphaStd, contactVol, reflMat, swapMat, hopfMat, Matrix.mulVec, dotProduct, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] <;> grind [Real.sin_sq_add_cos_sq]
