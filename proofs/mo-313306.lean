import OMAStatements.S_mo_313306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  let e : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun p => (p.1 + p.2, p.1 + 2 * p.2)
      invFun := fun p => (2 * p.1 - p.2, p.2 - p.1)
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro c x; ext <;> simp <;> ring
      left_inv := by intro x; ext <;> simp <;> ring
      right_inv := by intro x; ext <;> simp <;> ring }
  have hr : LinearMap.range (e : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) = ⊤ := LinearEquiv.range e
  have hax : Module.finrank ℚ OMA.S_mo_313306.axis = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker (LinearMap.snd ℚ ℚ ℚ)
    rw [LinearMap.range_eq_top.mpr LinearMap.snd_surjective] at this
    simp only [finrank_top, Module.finrank_prod, Module.finrank_self] at this
    show Module.finrank ℚ (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)) = 1
    omega
  refine ⟨e, by simp [e], by simp [e], by simp [e], by simp [e], ?_, ?_⟩
  · rw [hr, top_inf_eq, hax]; norm_num
  · rw [hr, hax]
    have := Submodule.finrank_quotient_add_finrank (⊤ : Submodule ℚ OMA.S_mo_313306.Plane)
    simp only [finrank_top] at this
    omega
