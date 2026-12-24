import OMAReductions.R_mo_134257_R2

open OMA.R_mo_134257_R2

theorem OMA.solution : OMA.R_mo_134257_R2.H1 := by
  intro r α β hr hα hrmod
  have hprime : (3 : ℕ).Prime := by decide
  have hpow : (3 : ZMod 13) ^ 3 = 1 := by decide
  have hord : orderOf (3 : ZMod 13) = 3 := by
    rcases hprime.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hpow) with h | h
    · exact ((by decide : (3 : ZMod 13) ≠ 1) (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hcop : (orderOf (3 : ZMod 13)).Coprime α := by
    rw [hord]
    exact hprime.coprime_iff_not_dvd.mpr hα
  have hr4 : (r : ZMod 13) ^ 4 = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (r ^ 4) 1 13).mpr hrmod
  have hβ4 : ((r : ZMod 13) ^ β) ^ 4 = 1 := by
    rw [← pow_mul, Nat.mul_comm β 4, pow_mul, hr4, one_pow]
  constructor
  · apply (mem_ppd_iff_order (by positivity) (by decide)).mpr
    refine ⟨by decide, ?_⟩
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcop.orderOf_pow.trans hord
  · intro h
    have horder := ((mem_ppd_iff_order (pow_pos hr β) (by decide)).mp h).2
    rw [Nat.cast_pow] at horder
    have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hβ4
    rw [horder] at hdiv
    exact (by decide : ¬ (3 : ℕ) ∣ 4) hdiv

