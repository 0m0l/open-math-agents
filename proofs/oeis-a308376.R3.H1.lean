import OMAReductions.R_oeis_a308376_R3

-- Step H1 of reductions/oeis-a308376.R3.lean (reduction PR #301345).

/-! Proof of the bridge step `H1` (own argument, proverW46): for `p = 3` take `k = m = 2`
(`2 * 2 = 4 ≡ 1 [MOD 3]`, `2 + 2 = 2 * 2`); for a prime `p > 3` and `x ≠ 0` in `ZMod p` take
`k = x.val` and `m = (x⁻¹).val`, so `k * m ≡ (x * x⁻¹).val = 1 [MOD p]`. -/

namespace OMA.W46A308376

theorem w46_val_pos {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) : 1 ≤ x.val := by
  rcases Nat.eq_zero_or_pos x.val with h | h
  · exact absurd ((ZMod.val_eq_zero x).mp h) hx
  · exact h

theorem w46_val_le {p : ℕ} [NeZero p] (x : ZMod p) : x.val ≤ p - 1 := by
  have := ZMod.val_lt x
  omega

end OMA.W46A308376

theorem OMA.solution : OMA.R_oeis_a308376_R3.H1 := by
  refine ⟨⟨2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, ⟨2, by norm_num⟩⟩, ?_⟩
  intro p hp hp3 t ⟨x, hx0, hxt⟩
  have hfact : Fact p.Prime := ⟨hp⟩
  have hinv0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
  refine ⟨x.val, (x⁻¹).val, OMA.W46A308376.w46_val_pos hx0, OMA.W46A308376.w46_val_le x,
    OMA.W46A308376.w46_val_pos hinv0, OMA.W46A308376.w46_val_le _, ?_, hxt⟩
  have h1 : ((x.val * (x⁻¹).val : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_inv_cancel₀ hx0]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
