import OMAStatements.S_mo_319642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319642.main := by
  intro V _ _ A σ σp σc
  have hd : ∀ z : ℂ, (A - z • (LinearMap.id : V →ₗ[ℂ] V)).dualMap =
      A.dualMap - z • (LinearMap.id : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V) := by
    intro z; ext ω v; simp [LinearMap.dualMap_apply]
  have h2 : σc = {z | ¬ Function.Injective (⇑(A.dualMap - z • (LinearMap.id : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V)))} := by
    ext z
    simp only [σc, Set.mem_setOf_eq]
    rw [← hd, LinearMap.dualMap_injective_iff]
  refine ⟨?_, h2, ?_⟩
  · ext z
    simp only [σ, σp, σc, Set.mem_union, Set.mem_setOf_eq, Function.Bijective]
    tauto
  · rw [h2]
    ext z
    simp only [Set.mem_setOf_eq]
    rw [injective_iff_map_eq_zero]
    constructor
    · intro h
      push Not at h
      obtain ⟨ω, h1, h2⟩ := h
      refine ⟨ω, h2, fun v => ?_⟩
      have := LinearMap.congr_fun h1 v
      simp [LinearMap.dualMap_apply] at this
      linear_combination this
    · rintro ⟨ω, hω, h⟩ hinj
      apply hω
      apply hinj
      ext v
      simp [LinearMap.dualMap_apply, h]
