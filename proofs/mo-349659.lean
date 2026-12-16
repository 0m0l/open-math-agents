-- Upstream: statements/mo-349659.lean (declaration OMA.S_mo_349659.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_349659
import Mathlib

open OMA.S_mo_349659

theorem OMA.solution : type_of% @OMA.S_mo_349659.main := by
  intro G _
  refine ⟨⟨⟨⊥, rfl⟩, ?_, ?_⟩, ⟨⟨⊥, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro H K hle hH
    rw [Set.mem_singleton_iff] at hH ⊢
    subst hH
    exact le_bot_iff.mp hle
  · intro g H hH
    rw [Set.mem_singleton_iff] at hH ⊢
    subst hH
    exact Subgroup.map_bot _
  · show Finite (⊥ : Subgroup G)
    infer_instance
  · intro H K hle hH
    have hf : Finite H := hH
    exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  · intro g H hH
    have hf : Finite H := hH
    exact Finite.of_surjective (fun x : H => (⟨conjHom g x, Subgroup.mem_map_of_mem _ x.2⟩ : H.map (conjHom g)))
      (by rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  · intro 𝒞 h
    refine ⟨⟨⊥, fun ℱ hℱ => ?_⟩, fun H K hle hH ℱ hℱ => (h ℱ hℱ).2.1 H K hle (hH ℱ hℱ),
      fun g H hH ℱ hℱ => (h ℱ hℱ).2.2 g H (hH ℱ hℱ)⟩
    obtain ⟨⟨H, hH⟩, hd, _⟩ := h ℱ hℱ
    exact hd H ⊥ bot_le hH
