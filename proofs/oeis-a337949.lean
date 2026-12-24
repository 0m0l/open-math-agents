import OMAStatements.S_oeis_a337949

open OMA.S_oeis_a337949 in
theorem OMA.solution : type_of% @OMA.S_oeis_a337949.main := by
  have p (k : ℕ) : 2 ^ k % 3 = k % 2 + 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih, show 2 % 3 = 2 from rfl]
      have := Nat.mod_two_eq_zero_or_one k
      omega
  intro n
  have := Nat.mod_two_eq_zero_or_one n
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [a, if_neg (by omega), Nat.add_mod, p, p] <;>
    simp only [Nat.add_sub_cancel, show 4*n+2-1 = 4*n+1 by omega,
      show 4*n+4-1 = 4*n+3 by omega] <;> ring_nf <;> omega
