import OMAReductions.R_oeis_a176934_R1_H2_R2

-- Agent: codex
-- Model: gpt-6.2-astra

private def sqMod (q b : ℕ) : ℕ → ℕ
  | 0 => b % q
  | a+1 => (sqMod q b a ^ 2) % q

private theorem sqMod_eq (q b a : ℕ) : sqMod q b a = b ^ (2 ^ a) % q := by
  induction a with
  | zero => simp [sqMod]
  | succ a ih =>
    calc
      sqMod q b (a+1) = (sqMod q b a ^ 2) % q := rfl
      _ = ((b ^ (2 ^ a)) ^ 2) % q := by rw [ih, ← Nat.pow_mod]
      _ = b ^ (2 ^ (a+1)) % q := by rw [← pow_mul, pow_succ]

private theorem notPrime_of_sqMod (a q : ℕ) (ha : 5 ≤ a) (hq : 1 < q)
    (hsmall : q < 7 ^ (32 : ℕ))
    (hmod : (sqMod q 7 a + sqMod q 10 a) % q = 0) :
    ¬ (7 ^ (2 ^ a) + 10 ^ (2 ^ a)).Prime := by
  have hd : q ∣ 7 ^ (2 ^ a) + 10 ^ (2 ^ a) := Nat.dvd_of_mod_eq_zero (by
    rw [Nat.add_mod]
    simpa only [sqMod_eq] using hmod)
  have he : 32 ≤ 2 ^ a := by
    calc
      32 = 2 ^ (5 : ℕ) := rfl
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have hlt : q < 7 ^ (2 ^ a) + 10 ^ (2 ^ a) :=
    lt_of_lt_of_le hsmall (le_trans (Nat.pow_le_pow_right (by decide : 0 < (7 : ℕ)) he)
      (Nat.le_add_right _ _))
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a176934_R1_H2_R2.H1 := by
  intro a hlo hhi
  interval_cases a
  · exact notPrime_of_sqMod 23 21466407184093308518401 (by decide) (by decide) (by norm_num) (by decide)
  · exact notPrime_of_sqMod 24 42025057938835203162113 (by decide) (by decide) (by norm_num) (by decide)
  · exact notPrime_of_sqMod 25 207567716353 (by decide) (by decide) (by norm_num) (by decide)
  · exact notPrime_of_sqMod 26 2491872201028927489 (by decide) (by decide) (by norm_num) (by decide)
  · exact notPrime_of_sqMod 27 624688009950804597276673 (by decide) (by decide) (by norm_num) (by decide)

