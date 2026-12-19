-- Credit: @zhibuzhibu
import OMAStatements.S_mo_327396

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_327396.main := by
  intro c hc
  rintro ⟨act, δ, hunit, hcounit, hbraid⟩
  have hδ : δ 1 = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := by
    apply (TensorProduct.lid ℂ ℂ).injective
    simpa using hcounit (1 : ℂ)
  have h := hbraid (1 : ℂ) (1 : ℂ)
  rw [hδ, TensorProduct.map_tmul] at h
  change (act 1 1) ⊗ₜ[ℂ] (1 : ℂ) =
    c • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) at h
  rw [hunit (1 : ℂ)] at h
  apply hc
  have hscalar := congrArg (TensorProduct.lid ℂ ℂ) h
  simpa [smul_eq_mul] using hscalar.symm
