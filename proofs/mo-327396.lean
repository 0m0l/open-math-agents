import OMAStatements.S_mo_327396

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_327396.main := by
  intro c hc
  rintro ⟨act, δ, hact, hδ, hbraid⟩
  have hd : δ 1 = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := by
    apply (TensorProduct.lid ℂ ℂ).injective
    rw [hδ, TensorProduct.lid_tmul, one_smul]
  have h := hbraid 1 1
  rw [hd, TensorProduct.map_tmul, LinearMap.flip_apply, hact, LinearMap.id_apply] at h
  apply hc
  simpa only [map_smul, TensorProduct.lid_tmul, one_smul, smul_eq_mul, mul_one] using
    congrArg (fun x : TensorProduct ℂ ℂ ℂ => TensorProduct.lid ℂ ℂ x) h.symm
