import OMAReductions.R_aist_hebbian_antihebbian_global_stability_R1

open Matrix

theorem OMA.solution : OMA.R_aist_hebbian_antihebbian_global_stability_R1.H1 := by
  intro k n τ A W M hτ hM hW hMeq
  have h1 : M⁻¹ * W * A = W := sub_eq_zero.mp <| by
    simpa [OMA.S_aist_hebbian_antihebbian_global_stability.rhsW] using hW
  have h2 : W * Wᵀ * M⁻¹ = M := by
    have h := sub_eq_zero.mp <| by
      simpa [OMA.S_aist_hebbian_antihebbian_global_stability.rhsM, hτ] using hMeq
    rwa [h1] at h
  have hsym : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  calc
    (M⁻¹ * W) * (M⁻¹ * W)ᵀ = M⁻¹ * (W * Wᵀ * M⁻¹) := by
      rw [transpose_mul, transpose_nonsing_inv, hsym, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = M⁻¹ * M := by rw [h2]
    _ = 1 := nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
