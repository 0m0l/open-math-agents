import OMAStatements.S_mo_511601

-- Graph on ℕ: 0 → 3 and n → n+1 for n ≥ 1, rank v - 1; the red source 0 only reaches the red vertex 3.
theorem OMA.solution : type_of% @OMA.S_mo_511601.main :=
  ⟨ℕ, fun u v => v = u + 1 + 2 * (1 - u), (· - 1), ⟨0⟩, fun _ => ⟨_, rfl⟩, wellFounded_lt.mono fun _ _ => by omega,
    fun v => ⟨fun n ⟨u, h, e⟩ => by simp at *; omega, fun b hb => by have := (hb ⟨v - 1, ·, rfl⟩); simp at *; omega⟩,
    fun ⟨_, h⟩ => by simpa [Nat.even_iff] using h 0⟩
