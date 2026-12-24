import OMAStatements.S_oeis_a350036

open OMA.S_oeis_a350036

-- The incumbent uses the order of 3 modulo the prime repunit.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/226414
-- A proper order is at most 8k/3, which makes its power of 3 smaller than p.
theorem OMA.solution : type_of% @OMA.S_oeis_a350036.main := by
  rintro k ⟨hdiv,hq⟩ p hp hpd
  have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpd
  have hc : 81^k+1 = 82*p := by rw [he, Nat.mul_div_cancel' hdiv]
  by_cases hk : k < 4
  · interval_cases k <;> norm_num at hc ⊢ <;> omega
  have hlow := Nat.pow_le_pow_right (by decide : 0 < 81) (by omega : 4 ≤ k)
  norm_num at hlow
  let := Fact.mk hp
  let : Fact (2 < p) := ⟨by omega⟩
  have hneg : (3 : ZMod p)^(4*k) = -1 := by
    have h0 : ((81^k+1 : ℕ) : ZMod p) = 0 := by rw [hc]; push_cast; simp
    push_cast at h0
    rw [pow_mul]; norm_num; linear_combination h0
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega)] at hneg
    simp at hneg
  let d := orderOf (3 : ZMod p)
  have h8 : d ∣ 8*k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 8*k = 4*k*2 by ring,pow_mul,hneg]; norm_num
  have h4 : ¬ d ∣ 4*k := fun h => ZMod.neg_one_ne_one (hneg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hfull : d = 8*k := by
    obtain ⟨t,ht⟩ := h8
    by_contra h
    have hsmall : 3*d ≤ 8*k := by
      have ht3 : 3 ≤ t := by
        by_contra! hlt
        interval_cases t
        · simp only [mul_zero] at ht; omega
        · simp only [mul_one] at ht; omega
        · simp only [mul_two] at ht
          exact h4 ⟨1,by omega⟩
      rw [ht, Nat.mul_comm d t]
      exact Nat.mul_le_mul_right d ht3
    have heq := pow_orderOf_eq_one (3 : ZMod p)
    have hmod : 3^d % p = 1 % p := by
      rw [← ZMod.natCast_eq_natCast_iff']; push_cast; exact heq
    have hd : 0 < d := by by_contra! hzero; simp [show d = 0 by omega] at ht; omega
    have hbound : p ≤ 3^d := by
      by_contra! hh
      rw [Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt (by omega)] at hmod
      have := Nat.pow_le_pow_right (by decide : 0 < 3) hd
      omega
    have hbig := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : d+5 ≤ 4*k)
    rw [pow_add,pow_mul] at hbig
    norm_num at hbig
    omega
  have hdvd : 8*k ∣ p-1 := hfull ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h3)
  obtain ⟨m,hm⟩ := hdvd
  rw [show p = 8*k*m+1 by omega,Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
