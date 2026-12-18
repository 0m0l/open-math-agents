import OMAStatements.S_oeis_a058799

open OMA.S_oeis_a058799 in
theorem OMA.solution : type_of% @OMA.S_oeis_a058799.main := fun n => by
  have r (n : ℕ) : running (n + 1) = ((running n).1 + ((n : ℤ) + 1) * (running n).2,
      (running n).2 + ((running n).1 + ((n : ℤ) + 1) * (running n).2)) := by rw [running]
  have s (n : ℕ) : ∑ j ∈ Finset.range (n + 1), (running j).1 = (running n).2 := by
    induction n with
    | zero => simp [running]
    | succ k ih => rw [Finset.sum_range_succ, ih, r]
  have b (n : ℕ) : frieze 2 n = (running n).2 := by
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => norm_num [frieze, running]
    | more k hk hk1 =>
      rw [frieze, hk, hk1, r (k + 1), r k]
      dsimp only
      push_cast
      ring
  rw [s]
  exact b n
