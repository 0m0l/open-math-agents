import OMAStatements.S_mo_413571

-- ways is at most n + 1, with equality iff n <= s p + p - 1 and s p <= n + (p - j) (test x = 0 and x = n);
-- s = n / p attains it, and Nat.div_eq_iff turns the bounds into the existence of i.
open OMA.S_mo_413571 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_413571.main := by
  intro n p j hp _ r
  have L : ∀ s, ways n p j s ≤ n + 1 := fun s => (card_filter_le _ _).trans (by simp)
  have B : ∀ s, n ≤ s * p + p - 1 → s * p ≤ n + (p - j) → ways n p j s = n + 1 := fun s _ _ => by
    rw [ways, filter_true_of_mem, card_range]
    simp
    omega
  have := (Nat.div_eq_iff hp (x := n)).1 rfl
  constructor
  · intro h
    have h := filter_card_eq ((le_antisymm (L r) (B (n / p) (by omega) (by omega) ▸ h _)).trans (card_range _).symm)
    have := h 0 (by simp)
    have := h n (by simp)
    exact ⟨r * p - n, by omega, (Nat.div_eq_iff hp).2 (by omega)⟩
  · rintro ⟨i, _, hd⟩ s
    have := (Nat.div_eq_iff hp).1 hd
    exact B r (by omega) (by omega) ▸ L s
