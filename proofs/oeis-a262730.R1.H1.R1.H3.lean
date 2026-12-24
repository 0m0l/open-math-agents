import OMAReductions.R_oeis_a262730_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a262730_R1_H1_R1.H3 := by
  intro m hm a b c hab hc hne
  have hcast : ((a + b : ℕ) : ZMod m) ≠ (c : ZMod m) := by
    intro h
    apply hne
    simpa only [ZMod.val_natCast_of_lt hab, ZMod.val_natCast_of_lt hc] using
      congrArg ZMod.val h
  have hdiff : (a : ZMod m) + (b : ZMod m) - (c : ZMod m) ≠ 0 := by
    rw [← Nat.cast_add]
    exact sub_ne_zero.mpr hcast
  simpa only [AddChar.mulShift_apply, mul_comm] using
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hdiff)
