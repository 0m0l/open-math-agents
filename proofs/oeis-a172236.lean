import OMAStatements.S_oeis_a172236

open OMA.S_oeis_a172236

theorem a172236_A_add (n m k : ℕ) : A n (m + k + 1) = A n (m + 1) * A n (k + 1) + A n m * A n k := by
  induction k generalizing m with
  | zero => simp [A]
  | succ k ih =>
    rw [show m + (k + 1) + 1 = (m + 1) + k + 1 by omega, ih (m + 1)]
    simp only [A]
    ring

theorem a172236_A_coprime (n k : ℕ) : Nat.Coprime (A n k) (A n (k + 1)) := by
  induction k with
  | zero => simp [A]
  | succ k ih =>
    simpa [A, Nat.add_comm] using ih.symm

-- The addition formula makes the gcd periodic in its first index.
theorem a172236_A_gcd_periodic (n k : ℕ) : Function.Periodic (fun m ↦ (A n m).gcd (A n k)) k := by
  intro m
  cases k with
  | zero => simp [A]
  | succ k =>
    change (A n (m + (k + 1))).gcd (A n (k + 1)) = _
    rw [← Nat.add_assoc, a172236_A_add]
    rw [Nat.gcd_mul_right_add_left (A n (k + 1)) (A n m * A n k) (A n (m + 1))]
    exact Nat.gcd_mul_left_left_of_gcd_eq_one (a172236_A_coprime n k)

theorem OMA.solution : type_of% @OMA.S_oeis_a172236.main := by
  intro r _ k₁ k₂
  induction k₁, k₂ using Nat.gcd.induction with
  | H0 k => simp [A]
  | H1 m k _ ih =>
    rw [Nat.gcd_rec m k, ← ih, Nat.gcd_comm (A r m)]
    exact ((a172236_A_gcd_periodic r m).map_mod_nat k).symm

