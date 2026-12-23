import OMAReductions.R_oeis_a000166_R1_H2_R4

theorem OMA.solution : OMA.R_oeis_a000166_R1_H2_R4.H1 := by
  intro n a _ he ha r hr hsmall d ⟨k, hk⟩
  have h := A000166.signed_mod_multiple d r k
  rw [show r + d * k = n by omega, he.neg_one_pow, hr.neg_one_pow, one_mul,
    neg_one_mul, ha, Nat.cast_pow] at h
  rw [← jacobiSym.mod_left' h, jacobiSym.pow_left]
  have := sq_nonneg (jacobiSym (a : ℤ) d)
  omega
