import OMAStatements.S_mo_358444
import Mathlib

open Matrix OMA.S_mo_358444

theorem OMA.solution : type_of% @OMA.S_mo_358444.main := by
  have R t : restriction t = !![-2 * t, 4 - 2 * t; 4 - 2 * t, -8] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [restriction, basis, scaledPotential, mul_apply, Fin.sum_univ_succ] <;> ring
  have F t (ht : denominator t ≠ 0) : transition t = 1 + t • (basis * (restriction t)⁻¹ * basisᵀ) := by
    unfold denominator at ht
    have h1 : t * (-t + 8) - 4 ≠ 0 := by contrapose! ht; linarith
    have h2 : t * 8 * 2 - (4 - t * 2) ^ 2 ≠ 0 := by contrapose! ht; nlinarith
    rw [R, inv_def, det_fin_two_of, adjugate_fin_two_of, Ring.inverse_eq_inv']
    ext i j; fin_cases i <;> fin_cases j <;> simp [transition, basis, denominator, vecMul, dotProduct, Fin.sum_univ_succ] <;> field_simp <;> ring
  exact ⟨by rw [R, det_fin_two_of]; norm_num, F, by simpa using F 0 (by norm_num [denominator])⟩
