import OMAStatements.S_oeis_a005043

open Polynomial OMA.S_oeis_a005043 in
theorem OMA.solution : type_of% @OMA.S_oeis_a005043.main := by
  let Q : ℤ[X] := 1 + X + X ^ 2
  let c (n k : ℕ) : ℤ := (Q ^ n).coeff k
  have stp (n k : ℕ) : c (n + 1) (k + 2) = c n (k + 2) + c n (k + 1) + c n k := by
    dsimp [c]; rw [pow_succ', add_mul, add_mul, one_mul, coeff_add, coeff_add,
      show k + 2 = k + 1 + 1 by omega, coeff_X_mul, show k + 1 + 1 = k + 2 by omega, coeff_X_pow_mul]
  have diff (n : ℕ) : Q * (Q ^ n).derivative = C (n : ℤ) * (Q ^ n + X * (C 2 * Q ^ n)) := by
    cases n with
    | zero => simp
    | succ n =>
      have qd : Q.derivative = 1 + C 2 * X := by dsimp [Q]; simp [derivative_pow]
      rw [derivative_pow_succ, qd, pow_succ]; push_cast; ring
  have nbr (n k : ℕ) : c n (k + 2) * ((k : ℤ) + 2) + c n (k + 1) * ((k : ℤ) + 1) + c n k * k =
      (n : ℤ) * (c n (k + 1) + 2 * c n k) := by
    have hx : (X ^ 2 * (Q ^ n).derivative).coeff (k + 1) = c n k * k := by
      cases k with
      | zero => rw [coeff_X_pow_mul']; norm_num
      | succ k => rw [show k + 1 + 1 = k + 2 by omega, coeff_X_pow_mul, coeff_derivative]; rfl
    have h := congrArg (fun P : ℤ[X] => P.coeff (k + 1)) (diff n)
    change ((1 + X + X ^ 2) * (Q ^ n).derivative).coeff (k + 1) = (C (n : ℤ) * (Q ^ n + X * (C 2 * Q ^ n))).coeff (k + 1) at h
    rw [add_mul, add_mul, one_mul, coeff_add, coeff_add, coeff_X_mul, hx, coeff_C_mul, coeff_add,
      coeff_X_mul, coeff_C_mul, coeff_derivative, coeff_derivative] at h
    push_cast at h; exact h
  have csym (n : ℕ) : c (n + 1) (n + 2) = c (n + 1) n := by
    have h := nbr (n + 1) n; push_cast at h
    have hz : ((n : ℤ) + 2) * (c (n + 1) (n + 2) - c (n + 1) n) = 0 := by linear_combination h
    rcases mul_eq_zero.1 hz with hm | hm
    · omega
    · exact sub_eq_zero.1 hm
  let R (n : ℕ) : ℤ := c n n - c n (n + 1)
  have sR (n : ℕ) : R (n + 1) = c n (n + 1) - c n (n + 2) := by
    cases n with
    | zero => norm_num [R, c, Q, coeff_add, coeff_X, coeff_X_pow, coeff_one]
    | succ n =>
      dsimp [R]; change c (n + 1 + 1) (n + 2) - c (n + 1 + 1) (n + 3) = _
      rw [stp (n + 1) n, stp (n + 1) (n + 1), csym n]; ring
  have req (n : ℕ) : riordan n = (R n : ℚ) := by
    induction n using Nat.twoStepInduction with
    | zero => norm_num [riordan, R, c, Q, coeff_add, coeff_X, coeff_X_pow, coeff_one]
    | one => norm_num [riordan, R, c, Q, coeff_add, coeff_X, coeff_X_pow, coeff_one]
    | more n h0 h1 =>
      have hr : ((n : ℤ) + 3) * R (n + 2) = ((n : ℤ) + 1) * (2 * R (n + 1) + 3 * R n) := by
        rw [show n + 2 = (n + 1) + 1 by omega, sR (n + 1), sR n, stp n n, stp n (n + 1)]
        have h1' := nbr n n; have h2' := nbr n (n + 1); push_cast at h2'
        dsimp [R]; linear_combination 2 * h1' - h2'
      rw [riordan, h0, h1]
      have h := congrArg (fun z : ℤ => (z : ℚ)) hr; push_cast at h
      have hn : (n : ℚ) + 3 ≠ 0 := by positivity
      field_simp; linarith
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [req]; change ((c (j + 1) (j + 1) - c (j + 1) (j + 2) : ℤ) : ℚ) = ((c (j + 1) (j + 1) - c (j + 1) j : ℤ) : ℚ)
  rw [csym j]
