import OMAStatements.S_arxiv_2207_03642
import Mathlib

namespace OMA.P_arxiv_2207_03642

open OMA.S_arxiv_2207_03642

theorem solution_main : type_of% @OMA.S_arxiv_2207_03642.main := by
  intro M J _ _ _ _ _ action σ τ hσ
  obtain ⟨hσc, hσm⟩ := hσ
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨hτc, hτm⟩
      refine ⟨hτc.mul hσc, fun g h => ?_⟩
      simp only [twist] at hτm
      simp only [] at hσm ⊢
      rw [hτm g h, hσm g h, map_mul]
      group
    · rintro ⟨hc, hm⟩
      refine ⟨?_, fun g h => ?_⟩
      · have : τ = fun g => (τ g * σ g) * (σ g)⁻¹ := by
          funext g; group
        rw [this]
        exact hc.mul hσc.inv
      · simp only [twist]
        have e := hm g h
        simp only [] at hσm e
        rw [hσm g h, map_mul] at e
        have e2 : τ (g * h) = τ g * σ g * (action g) (τ h) * (σ g)⁻¹ := by
          calc τ (g * h) = (τ (g * h) * (σ g * (action g) (σ h))) *
                ((action g) (σ h))⁻¹ * (σ g)⁻¹ := by group
            _ = _ := by rw [e]; group
        rw [e2]; group
  · funext g x
    simp only [twist]
    group

end OMA.P_arxiv_2207_03642

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03642.main :=
  OMA.P_arxiv_2207_03642.solution_main
