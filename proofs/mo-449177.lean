import OMAStatements.S_mo_449177
open OMA.S_mo_449177
open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_449177.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ ι l f μ
    rw [setwise, nhds_iInf]
    simp only [nhds_induced, tendsto_iInf, tendsto_comap_iff, Function.comp_def]
    exact ⟨fun h s hs => h ⟨s, hs⟩, fun h s => h s s.property⟩
  · intro h
    have hc : Continuous (diracProba : ℝ → ProbabilityMeasure ℝ) := continuous_diracProba
    have he : @Continuous _ _ (setwise ℝ) inferInstance
        (fun ν : ProbabilityMeasure ℝ => ν.toMeasure {0}) := by
      unfold setwise
      exact continuous_iInf_dom (i := ⟨{0}, measurableSet_singleton 0⟩) continuous_induced_dom
    rw [h] at he
    have hopen : IsOpen ({0} : Set ℝ) := by
      have hh := (he.comp hc).isOpen_preimage (Set.Ioi (0 : ENNReal)) isOpen_Ioi
      convert hh using 1
      ext x
      by_cases hx : x = 0 <;>
        simp [Function.comp_def, diracProba, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)), Pi.single_apply, hx]
    exact not_isOpen_singleton 0 hopen
  · intro X _ _ _ μ
    letI := borel (ProbabilityMeasure X)
    letI : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
    have hc : Continuous (diracProba : X → ProbabilityMeasure X) := continuous_diracProba
    have hm : Measurable (diracProba : X → ProbabilityMeasure X) := hc.measurable
    letI : IsProbabilityMeasure (μ.toMeasure.map diracProba) := Measure.isProbabilityMeasure_map hm.aemeasurable
    refine ⟨⟨μ.toMeasure.map diracProba, inferInstance⟩, ?_⟩
    intro A hA
    exact Measure.map_apply hm hA
