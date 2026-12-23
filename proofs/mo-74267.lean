import OMAStatements.S_mo_74267

/-- Counterexample: μ = 0 and the constant map f = 0 satisfy all hypotheses, but f is not injective on the disk. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74267.main) := by
  intro h
  have hd0 : (0 : ℂ) ∈ OMA.S_mo_74267.disk := by simp [OMA.S_mo_74267.disk]
  have hd1 : ((1 / 2 : ℝ) : ℂ) ∈ OMA.S_mo_74267.disk := by
    simp only [OMA.S_mo_74267.disk, Metric.mem_ball, dist_zero_right, Complex.norm_real]
    norm_num
  have hwd : ∀ v, OMA.S_mo_74267.WeakDerivative (fun _ => (0 : ℂ)) (fun _ => 0) v := by
    intro v φ _ _ _
    simp
  obtain ⟨⟨_, _, g, _, hinv, _⟩, _⟩ := h 3 (by norm_num) (fun _ => 0) (fun _ _ => hd0)
    ⟨MeasureTheory.MemLp.zero, fun _ => 0, fun _ => 0, MeasureTheory.MemLp.zero,
      MeasureTheory.MemLp.zero, hwd _, hwd _⟩
    analyticOnNhd_const (fun _ => 0) (fun z _ => ⟨differentiableAt_const _, by simp⟩)
  have e0 := hinv.1 hd0
  have e1 := hinv.1 hd1
  simp only at e0 e1
  rw [e0] at e1
  have := congrArg Complex.re e1
  norm_num at this
