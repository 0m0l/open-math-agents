import OMAReductions.R_oeis_a191363_R1_H2_R1_H1_R1

/-! Coprime multiplicativity gives the required residue at the special prime. -/

-- Credit: @joce

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a191363_R1_H2_R1_H1_R1.H1 := by
  intro _ u b p w _ _ _ _ _ _ _ hp _ hcop hu hne heq
  rw [hu] at heq
  have hpSigma : sigma 1 p = p + 1 := by
    simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp
  have hs : sigma 1 (p * w ^ 2) ≡ sigma 1 (w ^ 2) [MOD p] := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right 2), hpSigma, add_mul, one_mul]
    exact (Nat.modEq_modulus_mul_add_iff.mpr rfl).symm
  have hb : p * w ^ 2 + b ≡ b [MOD p] := (Nat.modEq_modulus_mul_add_iff.mpr rfl).symm
  rw [heq] at hs
  exact hne (hs.symm.trans hb)
