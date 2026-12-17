import OMAStatements.S_mo_409040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409040.main := by
  intro m r s A E hsurj hzero E₂
  have hker : ∀ y, y ∈ LinearMap.ker E₂ ↔ (E y).2 = 0 := fun y => by
    simp [E₂]
  have hrange : LinearMap.range A = LinearMap.ker E₂ := by
    ext y
    rw [hker]
    constructor
    · rintro ⟨x, rfl⟩
      exact hzero x
    · intro hy
      obtain ⟨x, hx⟩ := hsurj (E y).1
      refine ⟨x, E.injective ?_⟩
      exact Prod.ext hx ((hzero x).trans hy.symm)
  refine ⟨hrange, ?_⟩
  intro v
  let F : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) × (Fin s → ℝ) :=
    E.symm.toLinearMap ∘ₗ LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ)
  have hF : Function.Injective F := E.symm.injective.comp LinearMap.inl_injective
  have hvF : v = F ∘ (Pi.basisFun ℝ (Fin r)) := by
    funext i
    simp [v, F, Pi.basisFun_apply]
  have hFr : LinearMap.range F = LinearMap.ker E₂ := by
    ext y
    rw [hker]
    constructor
    · rintro ⟨a, rfl⟩
      simp [F]
    · intro hy
      refine ⟨(E y).1, ?_⟩
      simp only [F, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.inl_apply]
      rw [LinearEquiv.symm_apply_eq]
      exact Prod.ext rfl hy.symm
  refine ⟨?_, ?_⟩
  · rw [hvF]
    exact (Pi.basisFun ℝ (Fin r)).linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hF)
  · rw [hvF, Set.range_comp, Submodule.span_image, (Pi.basisFun ℝ (Fin r)).span_eq,
      Submodule.map_top, hFr, hrange]
