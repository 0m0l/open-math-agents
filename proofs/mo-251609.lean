import OMAStatements.S_mo_251609

private lemma tendsto_gaussianWeight_one {d : ℕ} (x : Fin d → ℤ) :
    Filter.Tendsto (fun s : ℝ => OMA.S_mo_251609.gaussianWeight s x) Filter.atTop (nhds 1) := by
  unfold OMA.S_mo_251609.gaussianWeight
  have hsq : Filter.Tendsto (fun s : ℝ => s ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' Filter.atTop
      ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun s hs => by dsimp; nlinarith)
      Filter.tendsto_id
  have hdiv : Filter.Tendsto (fun s : ℝ => -(OMA.S_mo_251609.sqNorm x) / s ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hexp : Filter.Tendsto (fun s : ℝ => Real.exp (-(OMA.S_mo_251609.sqNorm x) / s ^ 2))
      Filter.atTop (nhds (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hdiv
  simpa [Real.exp_zero] using hexp

theorem OMA.solution : type_of% @OMA.S_mo_251609.main := by
  intro d S E1 E2
  unfold OMA.S_mo_251609.regEnergyDiff
  have hterm : ∀ x ∈ S,
      Filter.Tendsto (fun s : ℝ => (E1 x - E2 x) * OMA.S_mo_251609.gaussianWeight s x)
        Filter.atTop (nhds (E1 x - E2 x)) := by
    intro x _
    simpa using (tendsto_const_nhds (x := E1 x - E2 x)).mul (tendsto_gaussianWeight_one x)
  exact tendsto_finsetSum S hterm
