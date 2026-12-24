import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R4
-- Credit: @Dolcruz

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4.H1 := by
  intro n p hp h2p
  obtain ⟨q, hq⟩ := hp.odd_of_ne_two h2p.ne'
  constructor
  · rintro ⟨j, -, hj⟩
    by_contra h
    push Not at h
    have : ∀ j, 2 * (n % p ^ j) + 1 ≤ p ^ j := fun j => by
      induction j with
      | zero => simp [Nat.mod_one]
      | succ j ih =>
        rw [Nat.mod_pow_succ, pow_succ]
        have := Nat.mul_le_mul_left (p ^ j) (show 2 * (n / p ^ j % p) ≤ 2 * q by have := h j; omega)
        subst hq
        nlinarith
    have := this j
    omega
  · rintro ⟨r, hr⟩
    refine ⟨r + 1, by omega, ?_⟩
    rw [Nat.mod_pow_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (p ^ r) hr.le, Nat.zero_le (n % p ^ r)]
