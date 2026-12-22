import OMAReductions.R_Mills_exists_prime_R1

-- Step Mills.exists-prime.R1.H2
-- Credit: @caa1982

open Real

theorem OMA.solution : OMA.R_Mills_exists_prime_R1.H2 := by
  intro q z16 z15 z13
  let u : ℕ → ℝ := fun n => (q n : ℝ) ^ (((3 ^ (n + 1) : ℕ) : ℝ)⁻¹)
  let v : ℕ → ℝ := fun n => ((q n + 1 : ℕ) : ℝ) ^ (((3 ^ (n + 1) : ℕ) : ℝ)⁻¹)
  have z0 : ∀ n, 0 ≤ u n := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have z3 : ∀ n, 0 ≤ v n := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have z1 : ∀ n, u n ^ (3 ^ (n + 1)) = (q n : ℝ) := fun n =>
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by positivity)
  have z2 : ∀ n, v n ^ (3 ^ (n + 1)) = ((q n + 1 : ℕ) : ℝ) := fun n =>
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by positivity)
  have z9 : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    apply le_of_pow_le_pow_left₀ (show 3 ^ (n + 2) ≠ 0 by positivity) (z0 (n + 1))
    rw [show 3 ^ (n + 2) = 3 ^ (n + 1) * 3 by ring, pow_mul, z1 n,
      show 3 ^ (n + 1) * 3 = 3 ^ (n + 2) by ring, z1 (n + 1)]
    exact_mod_cast z15 n
  have z5 : StrictAnti v := by
    apply strictAnti_nat_of_succ_lt
    intro n
    apply lt_of_pow_lt_pow_left₀ (3 ^ (n + 2)) (z3 n)
    rw [z2 (n + 1), show 3 ^ (n + 2) = 3 ^ (n + 1) * 3 by ring, pow_mul, z2 n]
    exact_mod_cast z13 n
  have z18 : ∀ n, u n < v n := by
    intro n
    apply lt_of_pow_lt_pow_left₀ (3 ^ (n + 1)) (z3 n)
    rw [z1 n, z2 n]
    push_cast
    linarith
  have z4 : ∀ m n, u m < v n := by
    intro m n
    calc u m ≤ u (max m n) := z9 (le_max_left m n)
      _ < v (max m n) := z18 (max m n)
      _ ≤ v n := z5.antitone (le_max_right m n)
  have z11 : BddAbove (Set.range u) := ⟨v 0, by rintro _ ⟨m, rfl⟩; exact (z4 m 0).le⟩
  let A : ℝ := ⨆ m, u m
  have z8 : 1 < u 0 := by
    apply lt_of_pow_lt_pow_left₀ (3 ^ 1) (z0 0)
    rw [one_pow, z1 0]
    have : (2 : ℝ) ≤ q 0 := by exact_mod_cast z16 0
    linarith
  have z6 : ∀ n, u n ≤ A := fun n => le_ciSup z11 n
  have z10 : ∀ n, A < v n := by
    intro n
    have z14 : A ≤ v (n + 1) := ciSup_le fun m => (z4 m (n + 1)).le
    exact lt_of_le_of_lt z14 (z5 (Nat.lt_succ_self n))
  refine ⟨A, lt_of_lt_of_le z8 (z6 0), ?_⟩
  intro n
  have z7 : 0 ≤ A := le_trans (z0 0) (z6 0)
  have z12 : (q n : ℝ) ≤ A ^ (3 ^ (n + 1)) := by
    rw [← z1 n]
    exact pow_le_pow_left₀ (z0 n) (z6 n) _
  have z17 : A ^ (3 ^ (n + 1)) < (q n : ℝ) + 1 := by
    have : A ^ (3 ^ (n + 1)) < v n ^ (3 ^ (n + 1)) :=
      pow_lt_pow_left₀ (z10 n) z7 (by positivity)
    rw [z2 n] at this
    push_cast at this
    exact this
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨z12, z17⟩
