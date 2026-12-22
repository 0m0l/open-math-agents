import OMAStatements.S_oeis_a286387

open OMA.S_oeis_a286387

-- stern (2^e x) = stern x, and for i = 2^e (2c+1) one has 2 * A103391 (1+i) - 3 = 2c+1 (also fine for i = 0),
-- so a i = stern ((2 * A103391 (1+i) - 3)^2), which depends only on A103391 (1+i).
theorem OMA.solution : type_of% @OMA.S_oeis_a286387.main := by
  have s (m : ℕ) : stern (2 * m) = stern m := by
    cases m <;> simp [stern, Nat.mul_succ]
  have t (e x : ℕ) : stern (2^e * x) = stern x := by
    induction e <;> simp [pow_succ', mul_assoc, *]
  have k (i : ℕ) : a i = stern ((2 * A103391 (1+i) - 3)^2) := by
    rcases eq_or_ne i 0 with rfl | hi
    · rfl
    obtain ⟨e, o, ⟨c, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hi
    simp [a, A103391, mul_pow, ← pow_mul, t, padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*c+1)]
    congr
    omega
  intro i j h
  rw [k, k, h]
