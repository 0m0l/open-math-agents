import OMAStatements.S_mo_315142

theorem OMA.solution : type_of% @OMA.S_mo_315142.main := by
  intro E I J _ _ _ _ even odd w σ τ ne no _ _ heven hodd
  have hpt : ∀ (p : Prop) [Decidable p] (x : E),
      (if p then -x else x) = x - (2 : ℚ) • (if p then x else 0) := by
    intro p _ x
    split_ifs <;> module
  have h1 : ∑ i, w (even i) =
      (∑ i, even i) - (2 : ℚ) • ∑ i, (if ne i then even (σ i) else 0) := by
    simp_rw [heven, hpt, Finset.sum_sub_distrib, ← Finset.smul_sum, Equiv.sum_comp σ even]
  have h2 : ∑ j, w (odd j) =
      (∑ j, odd j) - (2 : ℚ) • ∑ j, (if no j then odd (τ j) else 0) := by
    simp_rw [hodd, hpt, Finset.sum_sub_distrib, ← Finset.smul_sum, Equiv.sum_comp τ odd]
  dsimp only
  rw [map_smul, map_sub, map_sum, map_sum, h1, h2]
  module
