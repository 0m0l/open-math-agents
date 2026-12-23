import OMAReductions.R_mo_149634_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/
open MeasureTheory

theorem OMA.solution : OMA.R_mo_149634_R1.H1 := by
  intro I X Y _ _ _ _ p hp
  classical
  constructor
  · rintro ⟨s, hs, he⟩ μ hμ
    letI := hμ
    refine ⟨μ.map s, Measure.isProbabilityMeasure_map hs.aemeasurable, ?_⟩
    intro i
    rw [Measure.map_map (hp i) hs]
    have : p i ∘ s = id := funext (he i)
    rw [this, Measure.map_id]
  · intro h x
    obtain ⟨ν, hν, he⟩ := h (Measure.dirac x) inferInstance
    letI := hν
    have ha (i : I) : ∀ᵐ y ∂ν, p i y = x := by
      have hh : ∀ᵐ z ∂(ν.map (p i)), z = x := by
        rw [he i]
        simp
      have hs : ∀ᵐ z ∂(ν.map (p i)), z ∈ ({x} : Set X) := by simpa using hh
      filter_upwards [(ae_map_iff (hp i).aemeasurable (measurableSet_singleton x)).mp hs] with y hy
      exact Set.mem_singleton_iff.mp hy
    exact (Filter.Eventually.exists (ae_all_iff.mpr ha))
