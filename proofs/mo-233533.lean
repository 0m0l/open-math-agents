import OMAStatements.S_mo_233533
theorem OMA.solution : type_of% @OMA.S_mo_233533.main := by
  intro V W _ _ _ _ S G H A B g h pos data
  have same (v) (hv : v ∈ LinearMap.ker S) : G v = (A / B) * H v := by
    obtain ⟨hg, hh, dg, dh, mx⟩ := data v hv
    have e := mx.hasDerivAt_eq_zero (dg.div dh (hh.trans_ne pos.ne'))
    rw [hg, hh, div_eq_zero_iff] at e
    have eq := sub_eq_zero.mp (e.resolve_right (pow_ne_zero 2 pos.ne'))
    rw [div_mul_eq_mul_div, eq_div_iff pos.ne']
    exact eq
  refine ⟨same, ?_⟩
  have hmem : G - (A / B) • H ∈ LinearMap.range S.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro v hv
    exact sub_eq_zero.mpr (same v hv)
  obtain ⟨ψ, hψ⟩ := hmem
  exact ⟨ψ, hψ.symm⟩
