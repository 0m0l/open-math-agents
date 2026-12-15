import OMAStatements.S_mo_154227

-- One anonymous-constructor term; the singular value count and rank-nullity parts close by simp.
theorem OMA.solution : type_of% @OMA.S_mo_154227.main := fun n M =>
  ⟨fun _ _ h => h.deriv ▸ M.le_opNorm _, fun _ => M.opNorm_le_bound, fun v => ⟨fun h => (h 0).unique (hasDerivAt_const 0 v), fun h t => by simp_all [hasDerivAt_const]⟩, by simp, by simp [LinearMap.finrank_range_add_finrank_ker]⟩
