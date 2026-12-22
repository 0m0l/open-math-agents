import OMAStatements.S_oeis_a253178

private abbrev base : ℕ := 12576017419215635147

-- The seven divisors cover all exponents modulo 64, a common period of the base.
private theorem cover (r : Fin 64) :
    ∃ p ∈ ([3, 5, 17, 257, 65537, 641, 6700417] : List ℕ),
      2 ≤ p ∧ p < base ∧ base ^ 64 ≡ 1 [MOD p] ∧
      2 * base ^ r.val + 1 ≡ 0 [MOD p] := by
  revert r
  decide +kernel

open OMA.S_oeis_a253178 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253178.main) := by
  intro h
  obtain ⟨k, hk, hprime⟩ := h 8384011612810423431 (by decide)
  obtain ⟨p, _, hp, hlt, hperiod, hdiv⟩ := cover ⟨k % 64, by omega⟩
  have hpow : base ^ k ≡ base ^ (k % 64) [MOD p] := by
    conv_lhs => rw [← Nat.mod_add_div k 64, pow_add, pow_mul]
    simpa using (hperiod.pow (k / 64)).mul_left _
  have hd := Nat.modEq_zero_iff_dvd.mp (((hpow.mul_left 2).add_right 1).trans hdiv)
  have hb : base ≤ base ^ k := by
    simpa using pow_le_pow_right₀ (by decide) hk
  exact Nat.not_prime_of_dvd_of_lt hd hp (by omega) hprime
