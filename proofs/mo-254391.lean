import OMAStatements.S_mo_254391

open OMA.S_mo_254391

theorem OMA.solution : type_of% @OMA.S_mo_254391.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p N r hp hN hnd
    have hpow : p ^ r ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    constructor
    · rw [padicValNat.mul (by omega : N ≠ 0) hpow,
        padicValNat.eq_zero_of_not_dvd hnd, padicValNat.prime_pow, zero_add]
    · exact Nat.mul_div_cancel N (Nat.pos_of_ne_zero hpow)
  · intro p q N r hp hq hqp hN
    have hpow : p ^ r ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    have hnd : ¬ q ∣ p ^ r := by
      intro hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp
        (hq.out.dvd_of_dvd_pow hd))
    rw [padicValNat.mul (by omega : N ≠ 0) hpow,
      padicValNat.eq_zero_of_not_dvd hnd, add_zero]
  · intro Rep add p c hc r₁ r₂
    rw [hc, pow_add]
  · intro d dI sw hd hle
    dsimp
    exact ⟨by omega, by omega, by omega, by omega⟩
