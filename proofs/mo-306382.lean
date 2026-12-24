import OMAStatements.S_mo_306382

open OMA.S_mo_306382

theorem OMA.solution : type_of% @OMA.S_mo_306382.main := by
  intro v hv _ U hU h0U hchar _
  refine ⟨?_, U, hU, h0U, subset_rfl, ?_⟩
  · set f := (fderiv ℝ v 0).toLinearMap
    have hf2 : f ^ 2 = 0 := by
      have h := LinearMap.aeval_self_charpoly f
      rw [hchar] at h
      simpa using h
    have h2 : ((2 : ℕ) : ℕ∞) = (2 : ℕ∞) := rfl
    rw [← h2, Module.End.genEigenspace_nat]
    simp [hf2]
  · intro x hx
    obtain ⟨α, hα0, ε, hε, hα⟩ :=
      ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
        (hv.contDiffAt (x := x)) 0
    refine ⟨α, hα0, ?_⟩
    have hIoo : Set.Ioo (0 - ε) (0 + ε) ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
    have hcont : ContinuousAt α 0 :=
      (hα 0 (by constructor <;> linarith)).continuousAt
    have hU' : ∀ᶠ t in nhds (0 : ℝ), α t ∈ U := by
      apply hcont.preimage_mem_nhds
      rw [hα0]
      exact hU.mem_nhds hx
    filter_upwards [hU', hIoo] with t ht1 ht2
    exact ⟨ht1, hα t ht2⟩
