import OMAStatements.S_mo_506822

-- Problem: Cousin's lemma for the unit interval (MathOverflow 506822)
-- Upstream: formal-conjectures statements/mo-506822.lean (declaration OMA.S_mo_506822.main)
-- Credit: @yhay81
-- The balls B(x, Ψ x), x ∈ [0,1], form an open cover of the compact interval [0,1]; take a
-- finite subcover.

theorem OMA.solution : type_of% @OMA.S_mo_506822.main := by
  intro Ψ hΨ
  obtain ⟨t, ht, hcover⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
    (fun x => Metric.ball x (Ψ x)) fun x hx => Metric.ball_mem_nhds x (hΨ x hx)
  exact ⟨t, ht, hcover⟩
