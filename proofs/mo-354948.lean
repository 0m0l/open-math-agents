import OMAStatements.S_mo_354948
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354948.main) := by
  intro h
  obtain ⟨-, -, -, -, h5⟩ := h
  apply h5
  refine ⟨0, 0, MeasureTheory.MemLp.zero, MeasureTheory.MemLp.zero, ?_⟩
  intro φ hφ _ hts
  have hz : φ = 0 := by
    have han : AnalyticOnNhd ℝ φ Set.univ := hφ.analyticOnNhd
    have hout : ((3 : ℝ), (0 : ℝ)) ∉ tsupport φ := by
      intro hm
      have := hts hm
      simp only [OMA.S_mo_354948.Domain, Set.mem_prod, Set.mem_Ioo] at this
      norm_num at this
    rw [notMem_tsupport_iff_eventuallyEq] at hout
    funext z
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) hout (Set.mem_univ z)
  subst hz
  simp
