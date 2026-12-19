import OMAReductions.R_OeisA234642_conjecture_R1_H1_R1

/-! For an odd prime power, use the next power of the same prime. -/

open OeisA234642

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R1_H1_R1.H1 := by
  intro m hm hshape
  rcases hshape with rfl | hpow
  · exact ⟨3, by decide, by decide⟩
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).1 hpow
  have hpodd := (Nat.odd_pow_iff hk.ne').1 hm
  have hp3 : 3 ≤ p := by
    obtain ⟨j, hj⟩ := hpodd
    have := hp.two_le
    omega
  have hrem : p % (p - 1) = 1 := by
    rw [Nat.mod_eq_sub_mod (by omega : p - 1 ≤ p), show p - (p - 1) = 1 by omega]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨p ^ (k + 1), hpodd.pow, Nat.totient_pos.mpr (pow_pos hp.pos _), ?_⟩
  rw [Nat.totient_prime_pow_succ hp, pow_succ, Nat.mul_mod_mul_left, hrem, mul_one]
