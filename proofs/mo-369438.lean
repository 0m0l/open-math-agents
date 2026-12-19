import OMAStatements.S_mo_369438
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369438.main) := by
  intro h
  obtain ⟨e⟩ := h ℤ ℤ LinearMap.id
  have htop : LinearMap.range ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).lTensor ℤ) = ⊤ := by
    rw [LinearMap.lTensor_id]; exact LinearMap.range_id
  have hsub : Subsingleton ((TensorProduct ℤ ℤ ℤ) ⧸ LinearMap.range ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).lTensor ℤ)) := by
    rw [htop]; infer_instance
  have h1 : (TensorProduct.lid ℤ ℤ) ((1:ℤ) ⊗ₜ[ℤ] (1:ℤ)) = 1 := by simp
  have h2 : e (e.symm ((1:ℤ) ⊗ₜ[ℤ] (1:ℤ))) = 0 := by
    rw [Subsingleton.elim (e.symm _) 0, map_zero]
  rw [LinearEquiv.apply_symm_apply] at h2
  rw [h2, map_zero] at h1
  exact zero_ne_one h1
