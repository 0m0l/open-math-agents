import OMAStatements.S_mo_508973

theorem OMA.solution : type_of% @OMA.S_mo_508973.main := by
  intro a b u v w huv
  have h1 : ⌊a + b - 1⌋ ≤ ⌊a⌋ + ⌊b⌋ := by
    have := Int.le_floor_add_floor a b
    have e : ⌊a + b - 1⌋ = ⌊a + b⌋ - 1 := by exact_mod_cast Int.floor_sub_one (a + b)
    omega
  have h2 : ∀ c : ℝ, (0 ≥ ⌊c⌋ ↔ c < 1) := by
    intro c
    have := @Int.floor_lt ℝ _ _ _ 1 c
    push_cast at this
    constructor
    · intro h; exact this.mp (by omega)
    · intro h; have := this.mpr h; omega
  refine ⟨⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by omega⟩⟩, ?_⟩
  rw [h2 a, h2 b]
