import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Filter Topology

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro g C order T k hn hsimple hreg hord hprop hcurv hstress hvan
  have htt : ∀ r : ℝ, 0 < r → T.traceTwo r = 0 := by
    intro r hr
    have hmono : StrictMono fun i => time ((Hierarchy.timePair r) i) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      simp [Hierarchy.timePair, time, Fin.append, Fin.addCases]
      linarith
    have hroot := hprop.reconstruction.root (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩)
      (Hierarchy.timePair r) hmono
    unfold Hierarchy.traceTwo
    rw [← hroot]
    apply hvan
    show StrictMono fun i => (Hierarchy.imaginaryTimes (Hierarchy.timePair r) i).im
    simpa [Hierarchy.imaginaryTimes] using hmono
  have hev : (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2) • T.traceTwo r) =ᶠ[𝓝[>] 0]
      fun _ => (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [htt r hr, smul_zero]
  have h1 := hprop.nonfree.shortDistance
  have h2 : Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2) • T.traceTwo r) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_congr' hev).2 tendsto_const_nhds
  have heq := tendsto_nhds_unique h1 h2
  have hpos := hprop.nonfree.amplitudePositive
  have hne : ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact hne heq
