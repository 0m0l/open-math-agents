import OMAStatements.S_mo_374299

open OMA.S_mo_374299 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_374299.main := by
  rintro G _ _ d hd add ⟨u, hu⟩
  constructor
  · intro z g h
    simp only [coeff, add, zpow_add₀ (Circle.coe_ne_zero z)]
  intro I l a z
  constructor
  · intro ha K hK ε he
    have fin := (hK.image hd).finite_of_discrete
    have ev : ∀ᶠ i in l, ∀ n ∈ d '' K, dist ((a i : ℂ) ^ n) ((z : ℂ) ^ n) < ε := by
      apply fin.eventually_all.mpr
      intro n _
      exact Metric.tendsto_nhds.mp (ha.zpow₀ n (Or.inl (Circle.coe_ne_zero z))) ε he
    refine ev.mono fun i hi g hg c hc => ?_
    rw [dist_eq_norm, ← sub_mul, norm_mul]
    apply lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hc)
    rw [← dist_eq_norm]
    exact hi (d g) ⟨g, hg, rfl⟩
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε he
    refine (h {u} isCompact_singleton ε he).mono fun i hi => ?_
    simpa [coeff, hu] using hi u rfl 1 (by simp)
