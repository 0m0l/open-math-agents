import OMAStatements.S_mo_286306

/-! The torsion-free cycle and lift-independence argument follows the proof by @Genbox. -/
theorem OMA.solution : type_of% @OMA.S_mo_286306.main := by
  intro R A B C _ _ _ _ _ _ _ _ _ _ d₁ d₀ r hr chain c c' u b b' h h' hc
  constructor
  · apply (smul_eq_zero_iff_right hr).mp
    rw [← map_smul, ← h, chain]
  · apply smul_right_injective B hr
    dsimp only
    rw [← h', hc, map_add, h, map_smul, smul_add]
