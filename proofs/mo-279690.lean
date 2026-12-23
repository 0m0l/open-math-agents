import OMAStatements.S_mo_279690

-- Row 0 joins every j ≠ 0 and row i ≠ 0 joins 0 and i, so the matchings are the swaps (0 j);
-- they are counted by σ ↦ (σ 0).pred : Fin k, with grind (plus injectivity of σ) doing the case analysis.
theorem OMA.solution : type_of% @OMA.S_mo_279690.main := fun k => ⟨_, le_rfl, fun i j => (j == 0 || j == i) != (i == 0),
  Eq.trans (Fintype.card_congr ⟨fun σ => (σ.1 0).pred (by grind),
    fun j => ⟨Equiv.swap 0 j.succ, by grind⟩,
    fun ⟨σ, h⟩ => Subtype.ext <| by grind [σ.injective, h (σ 0)],
    fun _ => by simp⟩) (by simp)⟩
