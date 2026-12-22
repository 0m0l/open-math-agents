import OMAStatements.S_arxiv_2306_14547

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_14547.main := by
  intro d hd q r β hq hr hβ _ _
  refine ⟨1, one_pos, ?_⟩
  intro N f hf c
  have hempty : IsEmpty (Fin N) := by
    refine ⟨fun j => ?_⟩
    obtain ⟨⟨hcd, hcs, _⟩⟩ := And.intro (hf.1 j) trivial
    have han : AnalyticOnNhd ℝ (f j) Set.univ := contDiff_omega_iff_analyticOnNhd.mp hcd
    haveI : Nontrivial (OMA.S_arxiv_2306_14547.Space d) := by
      haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      infer_instance
    obtain ⟨z, hz⟩ : ∃ z, z ∉ tsupport (f j) := by
      by_contra h
      push Not at h
      have : IsCompact (Set.univ : Set (OMA.S_arxiv_2306_14547.Space d)) :=
        hcs.isCompact.of_isClosed_subset isClosed_univ (fun x _ => h x)
      exact noncompact_univ _ this
    have hzero : Set.EqOn (f j) 0 Set.univ :=
      han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
        (notMem_tsupport_iff_eventuallyEq.mp hz)
    have h2 := hf.2 j j
    have hfz : f j = 0 := funext fun x => hzero (Set.mem_univ x)
    simp [hfz] at h2
    exact absurd h2.symm (by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this])
  have hr0 : 0 < r / 2 := by linarith
  unfold OMA.S_arxiv_2306_14547.mixedNorm
  simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
  rw [Real.zero_rpow hr0.ne']
  simp only [ENNReal.ofReal_zero, lintegral_zero]
  rw [ENNReal.zero_rpow_of_pos (by positivity), lintegral_zero,
    ENNReal.zero_rpow_of_pos (by positivity)]
  exact zero_le
