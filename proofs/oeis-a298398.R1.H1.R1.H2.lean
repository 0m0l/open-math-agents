import OMAReductions.R_oeis_a298398_R1_H1_R1

/-! `b ≡ 1 (mod t)` gives `t ∣ b^N - 1`. Since `b` is odd, `b^N = 2k + 1`, so
`(b^N + 1)/2 - 1 = k` and `b^N - 1 = 2k`; `t` is odd, hence coprime to 2, so `t ∣ k`. -/

theorem OMA.solution : OMA.R_oeis_a298398_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a298398_R1_H1_R1.H2
  intro b t N hb ht hbt
  have hpow : b ^ N % t = 1 % t := by rw [Nat.pow_mod, hbt, one_pow]
  have h1 : t ∣ b ^ N - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hb.pos)).mp hpow.symm
  obtain ⟨k, hk⟩ := (hb.pow : Odd (b ^ N))
  rw [hk] at h1 ⊢
  rw [show (2 * k + 1 + 1) / 2 - 1 = k by omega]
  rw [show 2 * k + 1 - 1 = 2 * k by omega] at h1
  have hcop : Nat.Coprime t 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by have := Nat.odd_iff.mp ht; omega)).symm
  exact hcop.dvd_of_dvd_mul_left h1
