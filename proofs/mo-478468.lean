import OMAStatements.S_mo_478468
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_478468.main := by
  intro X _ _ _ _ I hI _ _ hU
  have hdirac : ∀ x : X, (∀ s ∈ I, x ∉ s) →
      ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ s ∈ I, μ s = 0 := by
    intro x hx
    refine ⟨Measure.dirac x, inferInstance, fun s hs => ?_⟩
    rw [Measure.dirac_apply' _ (hI s hs), Set.indicator_of_notMem (hx s hs)]
  refine ⟨fun ⟨x, hx⟩ => hdirac x hx, ?_, ?_, ?_⟩
  · rintro ⟨μ, hμ, h0⟩
    obtain ⟨K, -, hK, hpos⟩ := MeasurableSet.univ.exists_lt_isCompact
      (μ := μ) (r := 0) (by simp)
    exact ⟨K, hK, fun hKI => by rw [h0 K hKI] at hpos; exact lt_irrefl _ hpos⟩
  · rintro ⟨f, hf, hinj, hc⟩
    refine ⟨Measure.map f volume, Measure.isProbabilityMeasure_map hf.measurable.aemeasurable,
      fun s hs => ?_⟩
    rw [Measure.map_apply hf.measurable (hI s hs)]
    have : (f ⁻¹' s) = f ⁻¹' (s ∩ Set.range f) := by
      ext t; simp
    rw [this]
    exact ((hc s hs).preimage hinj).measure_zero _
  · rintro ⟨f, hfI, hcof⟩
    constructor
    · rintro ⟨μ, hμ, h0⟩ huniv
      have := h0 _ huniv
      simp at this
    · intro huniv
      have hUI : (⋃ n, f n) ∈ I := hU f hfI
      have hne : (⋃ n, f n) ≠ Set.univ := fun h => huniv (h ▸ hUI)
      obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
      refine hdirac x (fun s hs hxs => ?_)
      obtain ⟨n, hn⟩ := hcof s hs
      exact hx (Set.mem_iUnion.2 ⟨n, hn hxs⟩)
