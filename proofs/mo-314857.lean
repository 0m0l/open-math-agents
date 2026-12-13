import OMAStatements.S_mo_314857

open Filter Topology OMA.S_mo_314857 in
theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hcont hhom x
  have ht : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hux : Tendsto (fun c : ℝ => u (c • x)) (𝓝[>] 0) (𝓝 (u 0)) := by
    apply hcont.tendsto.comp
    simpa using ht.smul_const x
  have hzero : Tendsto (fun c : ℝ => c • u (c • x)) (𝓝[>] 0) (𝓝 0) := by simpa using ht.smul hux
  have heq : (fun c : ℝ => c • u (c • x)) =ᶠ[𝓝[>] 0] (fun _ => u x) := by
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    simp [hhom c hc, smul_smul, hc.ne']
  exact tendsto_nhds_unique tendsto_const_nhds (hzero.congr' heq)
