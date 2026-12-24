import OMAStatements.S_mo_247377

open OMA.S_mo_247377

theorem OMA.solution : type_of% @OMA.S_mo_247377.main := by
  have fin : ∀ n x : ℕ, fFin n x = x + n := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold fFin at *
      rw [Function.iterate_succ_apply', ih]
      rfl
  have dbl : ∀ x : ℕ, fOmega x = 2 * x := by
    intro x
    rw [fOmega, fin, Nat.two_mul]
  have iter : ∀ n x : ℕ, fOmegaAdd n x = 2 ^ n * x := by
    intro n x
    induction n with
    | zero => simp [fOmegaAdd]
    | succ n ih =>
      unfold fOmegaAdd at ih ⊢
      rw [Function.iterate_succ_apply', dbl, ih, Nat.pow_succ,
        Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
  have diag : ∀ x : ℕ, fOmegaTwo x = 2 ^ x * x := fun x => iter x x
  refine ⟨fin, dbl, iter, diag, ?_, ?_, ?_, ?_⟩
  · intro n a b h
    rw [fin, fin]
    exact Nat.add_lt_add_right h n
  · intro a b h
    rw [dbl, dbl]
    exact Nat.mul_lt_mul_of_pos_left h (by decide)
  · intro n a b h
    rw [iter, iter]
    exact Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))
  · intro a b h
    rw [diag, diag]
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide) : 0 < 2 ^ a))
      (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) h.le))
