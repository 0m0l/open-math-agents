import OMAStatements.S_oeis_a244628

theorem OMA.solution : type_of% @OMA.S_oeis_a244628.main := by
  rintro (_ | p) hp hm
  · omega
  letI := Fact.mk hp
  have h : legendreSym (p+1) 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have e : ((2^((p+1)/2) : ℕ) : ZMod (p+1)) = -1 := by
    simpa [h] using (legendreSym.eq_pow (p+1) 2).symm
  rw [Nat.succ_sub_one, show p/2=(p+1)/2 by omega]
  simpa only [ZMod.val_natCast,ZMod.val_neg_one] using congrArg ZMod.val e
