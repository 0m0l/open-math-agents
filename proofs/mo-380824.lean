import OMAStatements.S_mo_380824

open OMA.S_mo_380824

theorem OMA.solution : type_of% @OMA.S_mo_380824.main := by
  refine ⟨fun R _ p _ _ x m => ?_, fun R _ x k hk => ?_, fun A _ p m _ hp ht => ?_,
    fun A M _ _ p f hp a ⟨r, hr⟩ => ?_⟩
  · have h : (1 + x) ^ (p ^ m) = 1 + x ^ (p ^ m) := by
      simpa using add_pow_char_pow (1 : R) x p m
    exact ⟨h, fun k hk hle => by simp [h, pow_eq_zero_of_le hle hk]⟩
  · have hs := geom_sum_mul (-x) k
    rw [neg_pow, hk] at hs
    linear_combination -hs
  · have aux (a : A) : ∃ t : ℤ, t • (m • a) = a := by
      obtain ⟨r, hr⟩ := ht a
      have hg := Nat.gcd_eq_gcd_ab m (p ^ r)
      rw [(hp.pow_right r : Nat.Coprime m (p ^ r)).gcd_eq_one] at hg
      refine ⟨Nat.gcdA m (p ^ r), ?_⟩
      have := congrArg (· • a) hg
      have hz : (p : ℤ) ^ r • a = 0 := mod_cast hr
      simp [add_smul, mul_comm _ (Nat.gcdB _ _), mul_smul, hz] at this
      rw [smul_comm] at this
      exact this.symm
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · obtain ⟨t, ht⟩ := aux (a - b)
      simp only [smul_sub, show m • a = m • b from hab, sub_self, smul_zero] at ht
      exact sub_eq_zero.mp ht.symm
    · obtain ⟨t, ht⟩ := aux a
      exact ⟨t • a, (smul_comm m t a).trans ht⟩
  · have h : (p ^ r) • f a = 0 := by
      rw [← map_nsmul, hr, map_zero]
    clear hr
    induction r with
    | zero => simpa using h
    | succ r ih => exact ih (hp _ (by rwa [← mul_smul, mul_comm, ← pow_succ]))
