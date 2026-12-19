import OMAStatements.S_mo_372590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372590.main := by
  intro R M _ _ _ _
  constructor
  · rintro ⟨B, -, hB⟩
    let eB : M ≃ₗ[R] Module.Dual R M :=
      LinearEquiv.ofBijective (B : M →ₗ[R] Module.Dual R M) hB
    exact ⟨(eB.rTensor M) ≪≫ₗ Module.Invertible.linearEquiv R M⟩
  · rintro ⟨e⟩
    refine ⟨TensorProduct.curry e.toLinearMap, fun x y => ?_,
      Module.Invertible.bijective_curry e⟩
    simp only [TensorProduct.curry_apply, LinearEquiv.coe_coe]
    rw [Module.Invertible.tmul_comm]
