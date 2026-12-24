import OMAReductions.R_oeis_a196750_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a196750

private theorem swing_choose : swing 6320 = Nat.choose 6320 3160 := by
  unfold swing
  rw [show 6320 / 2 = 3160 by decide, pow_two,
    Nat.choose_eq_factorial_div_factorial (by decide : 3160 ≤ 6320),
    show 6320 - 3160 = 3160 by decide]

private theorem no_div (p : ℕ) (hp : p.Prime) (hb : Nat.log p 6320 < 14)
    (hc : ∀ i ∈ Finset.Ico 1 14, ¬ p ^ i ≤ 3160 % p ^ i + 3160 % p ^ i) :
    ¬ p ∣ swing 6320 := by
  rw [swing_choose]
  have hz : (Nat.choose 6320 3160).factorization p = 0 := by
    rw [Nat.factorization_choose hp (by decide : 3160 ≤ 6320) hb]
    apply Finset.card_eq_zero.mpr
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
    intro hi
    exact hc i (Finset.mem_Ico.mpr hi.1) (by simpa using hi.2)
  intro hd
  have := hp.factorization_pos_of_dvd (Nat.choose_ne_zero (by decide : 3160 ≤ 6320)) hd
  omega

theorem OMA.solution : OMA.R_oeis_a196750_R1.H2 := by
  intro k hk
  change k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6320 at hk
  rcases hk with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · change ¬ 3 ∣ swing 6320 ∧ ¬ 5 ∣ swing 6320 ∧ ¬ 7 ∣ swing 6320 ∧ ¬ 11 ∣ swing 6320
    refine ⟨no_div 3 (by decide) (by decide) (by decide), ?_⟩
    exact ⟨no_div 5 (by decide) (by decide) (by decide),
      no_div 7 (by decide) (by decide) (by decide),
      no_div 11 (by decide) (by decide) (by decide)⟩

