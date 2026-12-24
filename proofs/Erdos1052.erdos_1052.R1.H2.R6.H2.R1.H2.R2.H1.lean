import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2

-- Credit: @josusanmartin

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2.H1 := by
  intro q r e hq hq2 h1 h2
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
  push_cast at h2
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hl := dvd_sub_pow_of_dvd_sub (show (q : ℤ) ∣ (r : ℤ) ^ e - -1 by
    simpa [add_comm] using Int.natCast_dvd_natCast.mpr h1) 1
  rw [pow_one, Odd.neg_one_pow hqodd] at hl
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ 2)).mpr (by simpa using hl)
  push_cast at hz
  have hpow : (((r : ZMod (q ^ 2))) ^ e) ^ q = ((r : ZMod (q ^ 2))) ^ e := by
    rw [← pow_mul, show e * q = (q - 1) * e + e by zify [hq.one_le]; ring, pow_add, pow_mul, h2, one_pow, one_mul]
  have hxe : ((r : ZMod (q ^ 2))) ^ e = -1 := by linear_combination hz - hpow
  have hne : (-1 : ZMod (q ^ 2)) ≠ 1 := by
    intro h
    have h2' : ((2 : ℕ) : ZMod (q ^ 2)) = 0 := by
      push_cast
      linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h2'
    have := Nat.le_of_dvd (by norm_num) h2'
    nlinarith [hq.two_le, Nat.lt_of_le_of_ne hq.two_le (Ne.symm hq2)]
  have h2e : ((r : ZMod (q ^ 2))) ^ (2 * e) = 1 := by
    rw [pow_mul', hxe]
    norm_num
  have hD : ((r : ZMod (q ^ 2))) ^ (2 * e).gcd (q - 1) = 1 := pow_gcd_eq_one.mpr ⟨h2e, h2⟩
  have hDe : ¬ (2 * e).gcd (q - 1) ∣ e := by
    rintro ⟨t, ht⟩
    apply hne
    rw [← hxe, ht, pow_mul, hD, one_pow]
  obtain ⟨d, hd⟩ : Even ((2 * e).gcd (q - 1)) := by
    by_contra hodd
    exact hDe ((Odd.coprime_two_right (Nat.not_even_iff_odd.mp hodd)).dvd_of_dvd_mul_left
      (by rw [mul_comm]; exact Nat.gcd_dvd_left _ _))
  obtain ⟨j, hj⟩ : d ∣ e := Nat.dvd_of_mul_dvd_mul_left (two_pos) (by
    rw [two_mul, ← hd]; exact Nat.gcd_dvd_left _ _)
  rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact absurd ⟨i, by rw [hd, hj, hi]; ring⟩ hDe
  · refine ⟨d, i, by rw [hj, hi], by rw [two_mul, ← hd]; exact Nat.gcd_dvd_right _ _, ?_⟩
    have hsplit : ((r : ZMod (q ^ 2))) ^ e = (((r : ZMod (q ^ 2))) ^ (2 * e).gcd (q - 1)) ^ i * ((r : ZMod (q ^ 2))) ^ d := by
      rw [← pow_mul, ← pow_add]
      congr 1
      rw [hd, hj, hi]
      ring
    rw [hD, one_pow, one_mul, hxe] at hsplit
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [← hsplit]; ring)
