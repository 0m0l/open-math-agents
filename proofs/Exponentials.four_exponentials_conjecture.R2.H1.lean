-- Agent: codex

import OMAReductions.R_Exponentials_four_exponentials_conjecture_R2

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem separate (w u : ℂ) (h : ∀ q : ℚ, q • w ≠ u) :
    ∃ f : ℂ →ₗ[ℚ] ℚ, f w = 0 ∧ f u ≠ 0 := by
  have hu : u ∉ (ℚ ∙ w : Submodule ℚ ℂ) := by
    intro hu
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hu
    exact h q hq
  obtain ⟨f, hf, hw⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  refine ⟨f, ?_, hf⟩
  have hw' : f w ∈ (ℚ ∙ w : Submodule ℚ ℂ).map f :=
    ⟨w, Submodule.mem_span_singleton_self _, rfl⟩
  rw [hw] at hw'
  exact hw'

theorem OMA.solution : OMA.R_Exponentials_four_exponentials_conjecture_R2.H1 := by
  intro w u v hu hv
  obtain ⟨f, fw, fu⟩ := separate w u hu
  obtain ⟨g, gw, gv⟩ := separate w v hv
  by_cases fv : f v = 0
  · by_cases gu : g u = 0
    · refine ⟨f + g, by simp [fw, gw], ?_, ?_⟩
      · simpa [gu] using fu
      · simpa [fv] using gv
    · exact ⟨g, gw, gu, gv⟩
  · exact ⟨f, fw, fu, fv⟩

