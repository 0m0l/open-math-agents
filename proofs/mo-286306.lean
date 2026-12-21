import OMAStatements.S_mo_286306
theorem OMA.solution : type_of% @OMA.S_mo_286306.main := by
  intro R A B C _ _ _ _ _ _ _ _ _ _ d₁ d₀ r hr chain c c' u b b' h h' hc
  constructor
  · exact (smul_eq_zero.mp (by rw [← map_smul, ← h, chain c])).resolve_left hr
  · exact smul_right_injective B hr (by show r • b' = r • (b + d₁ u); rw [← h', hc, map_add, map_smul, h, smul_add])
