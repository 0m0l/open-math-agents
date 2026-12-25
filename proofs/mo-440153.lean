import OMAStatements.S_mo_440153

theorem OMA.solution : type_of% @OMA.S_mo_440153.main := by
  have hw : Filter.Tendsto (fun t : ℝ => (t : ℂ) * Complex.I * riemannZeta (1 + (t : ℂ) * Complex.I))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa [Function.comp_def] using riemannZeta_residue_one.comp (tendsto_nhdsWithin_iff.2
      ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun t ht => by simpa using ht⟩ :
      Filter.Tendsto (fun t : ℝ => (1 : ℂ) + (t : ℂ) * Complex.I) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 1 {1}ᶜ))
  simpa [Function.comp_def, Pi.div_def] using hw.div ((Complex.continuous_ofReal.tendsto _).comp hw.norm) (by simp)
