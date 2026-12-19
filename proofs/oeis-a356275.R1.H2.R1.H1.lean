import OMAReductions.R_oeis_a356275_R1_H2_R1

-- Markus Sigg's OEIS A356275, unit-cofactor reduction by @YizhiJiao.
theorem OMA.solution : OMA.R_oeis_a356275_R1_H2_R1.H1 := by
  intro a ha b he _ _ _ _ hnd _ _ hv
  have hpow : 1 < a ^ 7 := one_lt_pow₀ (by omega) (by decide)
  have hb : b ≠ 0 := by omega
  have hp : 0 < a.factorization a.minFac :=
    Nat.pos_of_ne_zero (Nat.factorization_minFac_ne_zero (by omega))
  apply hnd
  apply (Nat.factorization_le_iff_dvd hb (by positivity)).mp
  intro q
  have h := hv a.minFac q
  rw [he, Nat.factorization_pow] at h
  change a.factorization a.minFac * b.factorization q ≤
    (7 * a.factorization a.minFac) * (3 * a + 1).factorization q at h
  rw [mul_comm 7, mul_assoc] at h
  rw [Nat.factorization_pow]
  exact Nat.le_of_mul_le_mul_left h hp
