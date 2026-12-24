import OMAStatements.S_oeis_a337830

open OMA.S_oeis_a337830

-- Previous proof credited @murkspi (#163627); shortened by @cgaray using Claude Code.

/-- Bundles the two small side conditions, and keeps the congruence in `ZMod` so that
`reduce_mod_char` can close it without reducing the exponent as a natural number. -/
private theorem isTerm_of_zmod (k : ℕ) (h : k % 2 = 1 ∧ 2 ≤ k)
    (hz : (6 : ZMod (k * (k - 1) / 2)) ^ ((k - 1) / 2) + 1 = 0) : isTerm k := by
  refine ⟨h.1, h.2, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337830.main) := by
  intro h
  have h₁ : isTerm 2843 := isTerm_of_zmod _ (by decide) (by reduce_mod_char)
  have h₂ : isTerm 2390123 := isTerm_of_zmod _ (by decide) (by reduce_mod_char)
  have h₃ : isTerm 46353707 := isTerm_of_zmod _ (by decide) (by reduce_mod_char)
  have h₄ : isTerm 10741127108027 := isTerm_of_zmod _ (by decide) (by reduce_mod_char)
  have h₅ : isTerm 2488944714598892747 := isTerm_of_zmod _ (by decide) (by reduce_mod_char)
  let k := 1320494079115394352107
  have hk : isTerm k := isTerm_of_zmod _ (by decide) (by reduce_mod_char)
  -- Five strictly smaller terms force the counterexample to have index at least six.
  classical
  have h₁₂ := Nat.count_strict_mono h₁ (by decide : _ < 2390123)
  have h₂₃ := Nat.count_strict_mono h₂ (by decide : _ < 46353707)
  have h₃₄ := Nat.count_strict_mono h₃ (by decide : _ < 10741127108027)
  have h₄₅ := Nat.count_strict_mono h₄ (by decide : _ < 2488944714598892747)
  have h₅ₖ := Nat.count_strict_mono h₅ (by decide : _ < k)
  have hcong := h (Nat.count isTerm k + 1) (by omega)
  rw [a337830, Nat.add_sub_cancel, Nat.nth_count hk] at hcong
  exact (show ¬ k ≡ 1 [MOD 406] by decide) hcong
