import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2

/-!
Replace the Euler-product helper pack with a direct valuation proof:
the summand is 2 modulo 4, so its exponent of 2 is exactly one.
The first formalization was contributed by @DPS0340.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2.H1 := by
  intro p e hp hp2 he
  have h : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h
    · have := hp.eq_two_or_odd.resolve_left hp2
      have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h4 with h4 | h4 <;>
        rw [show k + k = 2 * k by omega, pow_mul] <;> norm_num [Nat.pow_mod, h4]
    · rw [Nat.pow_mod, h, one_pow]
      decide
  have h1 := Nat.prime_two.pow_dvd_iff_le_factorization
    (n := 1 + p ^ e) (k := 1) (by omega)
  have h2 := Nat.prime_two.pow_dvd_iff_le_factorization
    (n := 1 + p ^ e) (k := 2) (by omega)
  norm_num only [pow_one, Nat.reducePow] at h1 h2
  omega
