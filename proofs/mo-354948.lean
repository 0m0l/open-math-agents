import OMAStatements.S_mo_354948

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354948.main) := by
  intro h
  apply h.2.2.2.2
  refine ⟨0, 0, MemLp.zero, MemLp.zero, ?_⟩
  intro φ hφ _ hs
  have hz : φ = 0 := by
    have hA : AnalyticOnNhd ℝ φ Set.univ := hφ.analyticOnNhd
    have hout : ((3 : ℝ), (0 : ℝ)) ∉ tsupport φ := by
      intro hm
      have := (hs hm).1
      norm_num at this
    have hev : φ =ᶠ[nhds ((3 : ℝ), (0 : ℝ))] 0 := notMem_tsupport_iff_eventuallyEq.mp hout
    funext z
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) hev (Set.mem_univ z)
  subst hz
  simp
