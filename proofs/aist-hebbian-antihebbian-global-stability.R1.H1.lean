import OMAReductions.R_aist_hebbian_antihebbian_global_stability_R1
import Mathlib

namespace OMA.P_HebbR1H1

open Matrix
open OMA.S_aist_hebbian_antihebbian_global_stability

theorem h1 : OMA.R_aist_hebbian_antihebbian_global_stability_R1.H1 := by
  intro k n τ A W M hτ hM hW hMe
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have e1 : M⁻¹ * W * A = W := by
    unfold rhsW at hW
    rcases smul_eq_zero.mp hW with h | h
    · norm_num at h
    · exact sub_eq_zero.mp h
  have e2 : M⁻¹ * W * A * Wᵀ * M⁻¹ = M := by
    unfold rhsM at hMe
    rcases smul_eq_zero.mp hMe with h | h
    · exact absurd (inv_eq_zero.mp h) hτ
    · exact sub_eq_zero.mp h
  rw [e1] at e2
  have hsym : Mᵀ = M := by
    have h := hM.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  rw [Matrix.transpose_mul, hinvT]
  calc M⁻¹ * W * (Wᵀ * M⁻¹) = M⁻¹ * (W * Wᵀ * M⁻¹) := by simp only [Matrix.mul_assoc]
    _ = M⁻¹ * M := by rw [e2]
    _ = 1 := Matrix.nonsing_inv_mul M hu

end OMA.P_HebbR1H1

theorem OMA.solution : OMA.R_aist_hebbian_antihebbian_global_stability_R1.H1 := OMA.P_HebbR1H1.h1
