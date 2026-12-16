import OMAStatements.S_mo_450711
import Mathlib

-- Problem: mo-450711
-- Upstream: https://mathoverflow.net/questions/450711
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_450711.main := by
  intro U K H _ _ _ _ _ _ _ _ _ B C D g r₁ r₂ k d₁ d₂ hk hchi
  have hmem : ∀ (u : U) (x : K), (u, x) ∈ LinearMap.ker (OMA.S_mo_450711.block B C D) ↔
      u + B x = 0 ∧ C u + D x = 0 := by
    intro u x
    simp [OMA.S_mo_450711.block, LinearMap.mem_ker]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · let f : LinearMap.ker (OMA.S_mo_450711.block B C D) →ₗ[ℂ] K :=
      (LinearMap.snd ℂ U K).comp (Submodule.subtype _)
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨⟨u, x⟩, hx⟩ h0
      have hx0 : x = 0 := h0
      subst hx0
      have h1 := ((hmem _ _).1 hx).1
      rw [map_zero, add_zero] at h1
      subst h1
      rfl
    have hle := LinearMap.finrank_le_finrank_of_injective hf
    have heq : Module.finrank ℂ (LinearMap.ker (OMA.S_mo_450711.block B C D)) =
        Module.finrank ℂ K := by omega
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hf
    ext x
    obtain ⟨⟨⟨u, y⟩, hy⟩, hxy⟩ := hs x
    have hyx : y = x := hxy
    subst hyx
    obtain ⟨h1, h2⟩ := (hmem _ _).1 hy
    have hu : u = - B y := eq_neg_of_add_eq_zero_left h1
    rw [hu, map_neg, neg_add_eq_zero] at h2
    exact h2.symm
  · let f : K →ₗ[ℂ] LinearMap.ker (OMA.S_mo_450711.block B C D) :=
      LinearMap.codRestrict _ ((-B).prod LinearMap.id) (by
        intro x
        refine (hmem (-B x) x).2 ⟨by simp, by simp [h]⟩)
    have hf : Function.Injective f := by
      intro x y hxy
      exact congrArg (fun z => z.1.2) hxy
    have hle := LinearMap.finrank_le_finrank_of_injective hf
    omega
  · rw [← hchi, hk, Module.finrank_fintype_fun_eq_card]
    simp
