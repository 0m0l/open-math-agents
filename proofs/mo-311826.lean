import OMAStatements.S_mo_311826

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f hf g
  have h1 : f 1 = 0 := by
    have := hf 1 1
    simp at this
    linarith
  have hpow : ∀ n : ℕ, f (g ^ n) = n * f g := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [pow_succ, hf, ih]
      push_cast
      ring
  have h2 := hpow (Nat.card G)
  rw [pow_card_eq_one', h1] at h2
  have hc : (0:ℤ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rcases mul_eq_zero.mp h2.symm with h | h
  · linarith
  · exact h
