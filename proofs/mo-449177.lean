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
    have he : @Continuous _ _ (setwise ℝ) inferInstance
        (fun ν : ProbabilityMeasure ℝ => ν.toMeasure {0}) :=
      continuous_iInf_dom (i := ⟨{0}, measurableSet_singleton 0⟩) continuous_induced_dom
    rw [h] at he
    have hc : Continuous (diracProba : ℝ → ProbabilityMeasure ℝ) := continuous_diracProba
    refine not_isOpen_singleton (0 : ℝ) ?_
    have hh := (he.comp hc).isOpen_preimage (Set.Ioi (0 : ENNReal)) isOpen_Ioi
    convert hh using 1
    ext x
    by_cases hx : x = 0 <;>
      simp [Function.comp_def, diracProba, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)), Pi.single_apply, hx]
  · intro X _ _ _ μ
    letI := borel (ProbabilityMeasure X)
    letI : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
    have hm := continuous_diracProba.measurable (α := X)
    letI : IsProbabilityMeasure (μ.toMeasure.map diracProba) := Measure.isProbabilityMeasure_map hm.aemeasurable
    exact ⟨⟨μ.toMeasure.map diracProba, inferInstance⟩, fun A hA => Measure.map_apply hm hA⟩
