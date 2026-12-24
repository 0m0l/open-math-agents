import OMAStatements.S_arxiv_2307_06194
import Mathlib

-- ID: arxiv-2307.06194
-- UTC: 2026-12-22T15:10:33Z
-- SHA: 6cac7419107a173b2b8301a3a73fcacaa76385e2
-- Model: GPT-6

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06194.main := by
  intro C _ _ G H F V hVF hex f fTwist hF hV hfTwist
  rw [hfTwist, comp_zero] at hF
  rw [hfTwist, zero_comp] at hV
  have : Epi (kernel.lift F V hVF) := hex.epi_kernelLift
  have hk : kernel.ι F ≫ f = 0 := by
    rw [← cancel_epi (kernel.lift F V hVF), kernel.lift_ι_assoc, hV, comp_zero]
  have hl : kernel.ι F ≫ kernel.lift F f hF = 0 := by
    rw [← cancel_mono (kernel.ι F), Category.assoc, kernel.lift_ι, hk, zero_comp]
  constructor
  · refine ⟨cokernel.desc (kernel.ι F) (kernel.lift F f hF) hl, ?_⟩
    rw [cokernel.π_desc_assoc, kernel.lift_ι]
  · calc
      f ≫ f = (kernel.lift F f hF ≫ kernel.ι F) ≫ f := by rw [kernel.lift_ι]
      _ = 0 := by rw [Category.assoc, hk, comp_zero]
