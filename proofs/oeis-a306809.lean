import OMAStatements.S_oeis_a306809


open Finset OMA.S_oeis_a306809

theorem OMA.solution : type_of% @OMA.S_oeis_a306809.main := fun n h => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  let T (j n : ℕ) : ℤ := ∑ k ∈ range (n + 1), n.choose k * b (k + j)
  have p j n : T j (n + 1) = T j n + T (j + 1) n := by
    simpa [T, add_assoc, add_comm 1] using sum_choose_succ_mul (fun i _ => (b (i + j) : ℤ)) n
  have e k : (b (k + 7) : ℤ) = 2 * b (k + 4) - b (k + 1) := by grind [b]
  have q : T 7 m = 2 * T 4 m - T 1 m := by simp [T, e, mul_sub, mul_sum, mul_left_comm]
  have r n : a n = T 0 n := rfl
  simp [r, p]
  linarith
