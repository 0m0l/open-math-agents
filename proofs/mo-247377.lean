import OMAStatements.S_mo_247377

open OMA.S_mo_247377

theorem OMA.solution : type_of% @OMA.S_mo_247377.main := by
  have hFin : ∀ n x : ℕ, fFin n x = x + n := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      change f0^[k + 1] x = x + (k + 1)
      rw [Function.iterate_succ_apply']
      have hk : f0^[k] x = x + k := ih x
      rw [hk]
      rfl
  have hOm : ∀ x : ℕ, fOmega x = 2 * x := by
    intro x
    rw [fOmega, hFin]
    omega
  have hOmAdd : ∀ n x : ℕ, fOmegaAdd n x = 2 ^ n * x := by
    intro n
    induction n with
    | zero => intro x; simp [fOmegaAdd]
    | succ k ih =>
      intro x
      change fOmega^[k + 1] x = 2 ^ (k + 1) * x
      rw [Function.iterate_succ_apply']
      have hk : fOmega^[k] x = 2 ^ k * x := ih x
      rw [hk, hOm, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
  have hOmTwo : ∀ x : ℕ, fOmegaTwo x = 2 ^ x * x := by
    intro x
    exact hOmAdd x x
  refine ⟨hFin, hOm, hOmAdd, hOmTwo, ?_, ?_, ?_, ?_⟩
  · intro n x y hxy
    rw [hFin, hFin]
    omega
  · intro x y hxy
    rw [hOm, hOm]
    omega
  · intro n x y hxy
    rw [hOmAdd, hOmAdd]
    exact Nat.mul_lt_mul_of_pos_left hxy (Nat.pow_pos (by decide))
  · intro x y hxy
    rw [hOmTwo, hOmTwo]
    have hpow : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hxy)
    have h1 : 2 ^ x * x < 2 ^ x * y := Nat.mul_lt_mul_of_pos_left hxy (Nat.pow_pos (by decide))
    have h2 : 2 ^ x * y ≤ 2 ^ y * y := Nat.mul_le_mul_right y hpow
    exact Nat.lt_of_lt_of_le h1 h2
