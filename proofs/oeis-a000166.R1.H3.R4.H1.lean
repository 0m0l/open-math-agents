import OMAReductions.R_oeis_a000166_R1_H3_R4

/-- In the prime field the signed period identifies the residue with the
power of the base. Its nonvanishing lets us apply Fermat's theorem. -/
theorem OMA.solution : OMA.R_oeis_a000166_R1_H3_R4.H1 := by
  intro n a k heq s q t hs hq hkt hdiv hnondvd
  let _ : Fact q.Prime := ⟨hq⟩
  have hsum : s + (n - s) = n := by omega
  have period := (A000166.signed_mod_period (n - s) s).of_dvd (Int.natCast_dvd_natCast.mpr hdiv)
  rw [hsum] at period
  have h := (ZMod.intCast_eq_intCast_iff _ _ q).mpr period
  push_cast at h ⊢
  rw [heq, Nat.cast_pow] at h
  have signed : (-1 : ZMod q) ^ (n - s) * (a : ZMod q) ^ k = numDerangements s := by
    apply mul_left_cancel₀ (pow_ne_zero s (neg_ne_zero.mpr one_ne_zero) : (-1 : ZMod q) ^ s ≠ 0)
    simpa only [← mul_assoc, ← pow_add, hsum] using h
  rw [← signed, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    ← pow_mul, hkt]
  apply ZMod.pow_card_sub_one_eq_one
  intro ha
  apply hnondvd ((ZMod.natCast_eq_zero_iff _ q).mp ?_)
  have hk : k ≠ 0 := by
    rintro rfl
    have := hq.two_le
    simp at hkt
    omega
  rw [← signed, ha, zero_pow hk, mul_zero]
