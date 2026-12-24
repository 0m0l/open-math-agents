import OMAReductions.R_oeis_a335653_R1

-- Previous proof credited @ermeth (#343258); shortened by @cgaray using Claude Code.

theorem OMA.solution : OMA.R_oeis_a335653_R1.H1 := by
  intro p j hp h
  cases (xor_eq_iff_left_eq ..).1 h
  by_cases hj : 22 ≤ j
  · have := Nat.pow_le_pow_right two_pos hj
    rw [← Nat.div_add_mod (_ ^^^ _) (2 ^ j), Nat.xor_div_two_pow, Nat.xor_mod_two_pow] at hp
    simp (disch := omega) [Nat.div_eq_of_lt, Nat.mod_eq_of_lt] at hp
    have ⟨d, _, hd, h1, h2⟩ := (by decide +kernel : ∀ r < 24, ∃ d < 242,
      1 < d ∧ 2 ^ 24 ≡ 1 [MOD d] ∧ d ∣ 2 ^ r + 2131099) (j % 24) (by omega)
    rw [← Nat.div_add_mod j 24, pow_add, pow_mul] at hp
    have := (Nat.prime_def.1 hp).2 _ (h1.pow _ |>.mul_right _ |>.add_right _ |>.dvd_iff dvd_rfl |>.2 (by simpa))
    omega
  interval_cases j <;> simp at hp <;> norm_num at hp

