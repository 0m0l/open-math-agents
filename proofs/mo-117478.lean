import OMAStatements.S_mo_117478
import Mathlib

open OMA.S_mo_117478

/-- In the statement, `ContDiff ℝ ⊤ u` is analyticity (`⊤ = ω`); an analytic function on
`ℝ³` with compact support vanishes identically. -/
theorem OMA.S_mo_117478.aux_zero (u : Space → ℝ) (hu : ContDiff ℝ ⊤ u)
    (hc : HasCompactSupport u) : u = 0 := by
  have ha : AnalyticOnNhd ℝ u Set.univ := hu.analyticOnNhd
  have hne : tsupport u ≠ Set.univ := hc.isCompact.ne_univ
  obtain ⟨z, hz⟩ : ∃ z, z ∉ tsupport u := by
    by_contra h
    push Not at h
    exact hne (Set.eq_univ_of_forall h)
  have hev : u =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  funext x
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) hev (Set.mem_univ x)

theorem OMA.S_mo_117478.aux_least (s : Set Space) : IsLeast (admissible s) 0 := by
  refine ⟨⟨le_refl 0, ?_⟩, fun C hC => hC.1⟩
  intro u hu hc
  have h0 := OMA.S_mo_117478.aux_zero u hu hc
  subst h0
  simp

theorem OMA.solution : type_of% @OMA.S_mo_117478.main := by
  refine ⟨0, ?_, ?_⟩
  · exact OMA.S_mo_117478.aux_least _
  · rw [mul_zero]
    exact OMA.S_mo_117478.aux_least _
