import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1_H2_R2

-- Credit: @mjkang-estrella. Elementary box count for @EN1AK's step,
-- using the reductions of @LordMike and @Oceanswave for Green's Problem 43.
theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1_H2_R2.H1 := by
  refine ⟨0, fun N _ a => ?_⟩
  -- Include zero so the set of admissible upper endpoints always has a maximum.
  let s := {q : ℕ | q ^ 100 ≤ N ^ 52}
  have hs : s.Finite := (Set.finite_Iic (N ^ 52)).subset fun q hq =>
    le_trans (Nat.le_self_pow (by decide : 100 ≠ 0) q) hq
  obtain ⟨b, hb, hmax⟩ := Set.exists_max_image s id hs ⟨0, by simp [s]⟩
  have hb' : b ^ 100 ≤ N ^ 52 := hb
  have hbox : (Set.Icc 1 b ×ˢ Set.Icc 1 b : Set (ℕ × ℕ)).ncard ^ 25 ≤ N ^ 26 := by
    rw [Set.ncard_prod, Set.ncard_Icc_nat, Nat.add_sub_cancel, ← sq, ← pow_mul]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
    rw [← pow_mul, ← pow_mul]
    exact hb'
  refine le_trans (Nat.pow_le_pow_left (Set.ncard_le_ncard ?_
    ((Set.finite_Icc 1 b).prod (Set.finite_Icc 1 b))) 25) hbox
  rintro ⟨p, q⟩ ⟨hp, hq, hpq, _, hqN, _⟩
  have hqb : q ≤ b := hmax q hqN.le
  exact ⟨⟨hp.pos, hpq.le.trans hqb⟩, hq.pos, hqb⟩
