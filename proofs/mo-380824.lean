import OMAStatements.S_mo_380824

open OMA.S_mo_380824

theorem OMA.solution : type_of% @OMA.S_mo_380824.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ p _ _ x m
    have h : (1 + x) ^ (p ^ m) = 1 + x ^ (p ^ m) := by
      simpa using add_pow_char_pow (1 : R) x p m
    refine ⟨h, ?_⟩
    intro k hk hle
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [h, hd, pow_add, hk, zero_mul, add_zero]
  · intro R _ x k hk
    have hz : (-x) ^ k = 0 := by
      rw [neg_eq_neg_one_mul, mul_pow, hk, mul_zero]
    have hs := geom_sum_mul (-x) k
    rw [hz] at hs
    linear_combination -hs
  · intro A _ p m _ hp ht
    have aux (a : A) : ∃ t : ℤ, t • (m • a) = a := by
      obtain ⟨r, hr⟩ := ht a
      have hc : Nat.Coprime m (p ^ r) := hp.pow_right r
      have hg := Nat.gcd_eq_gcd_ab m (p ^ r)
      rw [hc.gcd_eq_one] at hg
      have hz : ((p ^ r : ℕ) : ℤ) • a = 0 := by rwa [natCast_zsmul]
      refine ⟨Nat.gcdA m (p ^ r), ?_⟩
      calc
        _ = (((m : ℤ) * Nat.gcdA m (p ^ r)) +
            (((p ^ r : ℕ) : ℤ) * Nat.gcdB m (p ^ r))) • a := by
          rw [add_zsmul, mul_comm (m : ℤ), mul_zsmul, natCast_zsmul,
            mul_comm (((p ^ r : ℕ) : ℤ)), mul_zsmul, hz, smul_zero, add_zero]
        _ = a := by rw [← hg, Int.natCast_one, one_zsmul]
    constructor
    · intro a b hab
      change m • a = m • b at hab
      obtain ⟨t, ht⟩ := aux (a - b)
      rw [smul_sub, hab, sub_self, smul_zero] at ht
      exact sub_eq_zero.mp ht.symm
    · intro a
      obtain ⟨t, ht⟩ := aux a
      exact ⟨t • a, (smul_comm m t a).trans ht⟩
  · intro A M _ _ p f hp a ha
    obtain ⟨r, hr⟩ := ha
    have h : (p ^ r) • f a = 0 := by
      rw [← map_nsmul, hr, map_zero]
    clear hr
    induction r with
    | zero => simpa using h
    | succ r ih =>
      apply ih
      apply hp
      rwa [← mul_smul, mul_comm, ← pow_succ]
