import OMAReductions.R_Erdos396_erdos_396_R11

-- Shorter proof by @g527727372, using the no-carry addition formula for division.
-- An odd quotient forces a carry when adding n to itself in base p.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11.H1 := by
  intro n p b hp hb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega) (Nat.log_lt_of_lt_pow (by omega) hb)]
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  rw [show 2 * n - n = n by omega]
  by_contra! hc
  apply Nat.not_even_iff_odd.mpr hj.2
  rw [two_mul, Nat.add_div_eq_of_add_mod_lt hc]
  exact Even.add_self _
