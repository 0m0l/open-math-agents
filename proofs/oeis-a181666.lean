import OMAStatements.S_oeis_a181666

-- Original Lean proof: @agchua (#23223); shorter argument: @MMexicann (#29835).

-- Forward: m = 2^f * c with 3c + 1 = 4^k, take x = 3m = 2^(f+2k) - 2^f. Backward: 3 divides 2^r - 1 forces r even,
-- and (4^(k+1) - 1)/3 is odd, so it is the odd part of 2^j times it.
open OMA.S_oeis_a181666 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a181666.main := fun m => by
  have t (k : ℕ) : 0 < 4 ^ k ∧ 4 ^ k % 3 = 1 := ⟨by positivity, by simp [pow_mod]⟩
  constructor
  · rintro ⟨hm, k, hk⟩
    have h := ordProj_mul_ordCompl_eq_self m 2
    rw [← oddPart, hk] at h
    have := t k
    refine ⟨3 * m, ⟨m.factorization 2 + 2 * k, _, Nat.le_add_right .., ?_⟩, by omega, by omega, by omega⟩
    rw [pow_add, pow_mul, show 2 ^ 2 = 4 from rfl, show 4 ^ k = 3 * ((4 ^ k - 1) / 3) + 1 by omega, mul_add, mul_one, Nat.add_sub_cancel]
    linarith
  · rintro ⟨x, ⟨i, j, hij, rfl⟩, hx, hd, rfl⟩
    refine ⟨by omega, ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, ← Nat.mul_sub_one] at hx hd ⊢
    have := (Coprime.pow_right j rfl).dvd_of_dvd_mul_left hd
    obtain ⟨k, rfl | rfl⟩ := even_or_odd' r
    · obtain _ | k := k
      · simp at hx
      refine ⟨k + 1, ?_⟩
      rw [pow_mul, pow_succ, pow_succ]
      norm_num
      have := t k
      rw [Nat.mul_div_assoc _ (by omega)]
      exact ordCompl_pow_mul_of_not_dvd j prime_two (by omega)
    · rw [pow_succ, pow_mul] at this
      norm_num at this
      have := t k
      omega
