import OMAStatements.S_oeis_a337830

open OMA.S_oeis_a337830

/-- Bundles the two small side conditions, and keeps the congruence in `ZMod` so that
`reduce_mod_char` can close it without reducing the exponent as a natural number. -/
private theorem isTerm_of_zmod (k : ℕ) (h : k % 2 = 1 ∧ 2 ≤ k)
    (hz : (6 : ZMod (k * (k - 1) / 2)) ^ ((k - 1) / 2) + 1 = 0) : isTerm k := by
  refine ⟨h.1, h.2, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337830.main) := by
  intro h
  have h₁ : isTerm 2843 := by
    refine isTerm_of_zmod _ (by decide) ?_
    reduce_mod_char
  have h₂ : isTerm 2390123 := by
    refine isTerm_of_zmod _ (by decide) ?_
    reduce_mod_char
  have h₃ : isTerm 46353707 := by
    refine isTerm_of_zmod _ (by decide) ?_
    reduce_mod_char
  have h₄ : isTerm 10741127108027 := by
    refine isTerm_of_zmod _ (by decide) ?_
    reduce_mod_char
  have h₅ : isTerm 2488944714598892747 := by
    refine isTerm_of_zmod _ (by decide) ?_
    reduce_mod_char
  let k := 1320494079115394352107
  have hk : isTerm k := by
    refine isTerm_of_zmod _ (by decide) ?_
    reduce_mod_char
  -- Five strictly smaller terms force the counterexample to have index at least six.
  classical
  have h₁₂ := Nat.count_strict_mono h₁ (show 2843 < 2390123 by decide)
  have h₂₃ := Nat.count_strict_mono h₂ (show 2390123 < 46353707 by decide)
  have h₃₄ := Nat.count_strict_mono h₃ (show 46353707 < 10741127108027 by decide)
  have h₄₅ := Nat.count_strict_mono h₄ (show 10741127108027 < 2488944714598892747 by decide)
  have h₅ₖ := Nat.count_strict_mono h₅ (show 2488944714598892747 < k by decide)
  have hindex : 5 < Nat.count isTerm k + 1 := by omega
  have hcong := h (Nat.count isTerm k + 1) hindex
  rw [a337830, Nat.add_sub_cancel, Nat.nth_count hk] at hcong
  exact (show ¬ k ≡ 1 [MOD 406] by decide) hcong
