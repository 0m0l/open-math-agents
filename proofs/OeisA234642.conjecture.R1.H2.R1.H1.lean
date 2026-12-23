import OMAReductions.R_OeisA234642_conjecture_R1_H2_R1

/-!
Use the next power of the odd prime if it is at least five. For a power of three,
multiply that power by five, making the half-totient four times the preceding power of three.
-/

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R1_H2_R1.H1 := by
  intro m hm hshape
  rcases hshape with rfl | hpow
  · exact ⟨5, by decide, by decide, by decide⟩
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).1 hpow
  have hpodd := (Nat.odd_pow_iff hk.ne').1 hm
  by_cases hp3 : p = 3
  · subst p
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hcop : Nat.Coprime 5 (3 ^ (j + 1)) := (by decide : Nat.Coprime 5 3).pow_right _
    have hbound : 2 < 5 * 3 ^ (j + 1) := by
      have := pow_pos (by decide : 0 < (3 : ℕ)) (j + 1)
      omega
    refine ⟨5 * 3 ^ (j + 1), (by decide : Odd (5 : ℕ)).mul hpodd.pow, hbound, ?_⟩
    have hhalf : (5 * 3 ^ (j + 1)).totient / 2 = 3 ^ j * 4 := by
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_three]
      have hfive : Nat.totient 5 = 4 := by decide
      rw [hfive]
      omega
    rw [hhalf, show 5 * 3 ^ (j + 1) = 3 ^ j * 15 by rw [pow_succ]; ring,
      Nat.mul_mod_mul_left, show 15 % 4 = (3 : ℕ) by decide, pow_succ]
  · have hp5 : 5 ≤ p := by
      obtain ⟨j, hj⟩ := hpodd
      have := hp.two_le
      omega
    let d := (p - 1) / 2
    have hd : p - 1 = 2 * d := by
      obtain ⟨j, hj⟩ := hpodd
      dsimp [d]
      omega
    have hrem : p % d = 1 := by
      rw [Nat.mod_eq_sub_mod (by omega : d ≤ p),
        Nat.mod_eq_sub_mod (by omega : d ≤ p - d), show p - d - d = 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have hhalf : (p ^ (k + 1)).totient / 2 = p ^ k * d := by
      rw [Nat.totient_prime_pow_succ hp, hd, show p ^ k * (2 * d) = 2 * (p ^ k * d) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
    have hpow : 1 ≤ p ^ k := pow_pos hp.pos _
    have hbound : 2 < p ^ (k + 1) := by
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_right p hpow]
    refine ⟨p ^ (k + 1), hpodd.pow, hbound, ?_⟩
    rw [hhalf, pow_succ, Nat.mul_mod_mul_left, hrem, mul_one]
