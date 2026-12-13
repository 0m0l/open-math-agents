import OMAStatements.S_mo_412327
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412327.main := by
  intro n X S hX hS htr
  have hsup : (⨆ μ : Module.End.Eigenvalues X, Module.End.eigenspace X (μ : ℂ)) = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp hX.orthogonalComplement_iSup_eigenspaces_eq_bot'
  have hsum : ∀ v, ∑ μ : Module.End.Eigenvalues X,
      (Module.End.eigenspace X (μ : ℂ)).starProjection v = v := by
    intro v
    exact hX.orthogonalFamily_eigenspaces'.sum_projection_of_mem_iSup v
      (by rw [hsup]; exact Submodule.mem_top)
  have h1 : (∑ μ : Module.End.Eigenvalues X,
      (Module.End.eigenspace X (μ : ℂ)).starProjection.toLinearMap ∘ₗ S) = S := by
    ext1 v
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    exact hsum (S v)
  refine ⟨h1, ?_⟩
  rw [← map_sum, h1, htr]
