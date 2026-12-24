import OMAStatements.S_oeis_a058347
-- Same vertical/horizontal recurrence argument, golfed: merged easy cases, inline cast_sub side conditions, simpa finish.

open OMA.S_oeis_a058347 in
theorem OMA.solution : type_of% @OMA.S_oeis_a058347.main := by
  let S (n k : ℕ) : ℚ := T n k / 2 ^ (n * k)
  let q (n : ℕ) : ℚ := (2 ^ n)⁻¹
  let F (n k : ℕ) : ℚ := 2 * (1 - q k) + 2 * (k - 2) * q n + 4 * q n * q k + 2 * (n - 1) * q k * (1 - q k)
  have qs (n : ℕ) : q (n + 1) = q n / 2 := by simp [q, pow_succ, div_eq_mul_inv, mul_comm]
  have zr (n : ℕ) : S 0 n = 0 := by simp [S, T]
  have zc (n : ℕ) : S n 0 = 0 := by rcases n with _ | _ | n <;> simp [S, T]
  have orow (n : ℕ) : S 1 n = n := by rcases n with _ | n <;> simp [S, T]
  have ocol (n : ℕ) : S n 1 = n := by
    have h1 (m : ℕ) : T m 1 = m * 2 ^ m := by
      induction m with | zero => rfl | succ m ih => cases m <;> simp [T, ih, pow_succ]; ring
    simp [S, h1]
  have vert (n k : ℕ) : S (n + 1) (k + 1) = q (k + 1) * S n (k + 1) + (1 - q (k + 1)) * S n k + F (n + 1) (k + 1) := by
    match n, k with
    | 0, _ | _ + 1, 0 => simp [orow, ocol, zr, zc, F, q]; ring
    | n + 1, k + 1 =>
        simp only [S, q, F]; rw [T]
        push_cast [Nat.cast_sub (Nat.le_self_pow (by omega : k + 3 ≠ 0) 2), Nat.cast_sub (Nat.one_le_two_pow (n := k + 2))]
        simp only [Nat.add_mul, Nat.mul_add, pow_add, pow_mul]; field_simp; ring
  have horiz (n k : ℕ) : S (n + 1) (k + 1) = q (n + 1) * S (n + 1) k + (1 - q (n + 1)) * S n k + F (k + 1) (n + 1) := by
    induction n generalizing k with
    | zero => simp [orow, zr, F, q]; ring
    | succ n ih =>
      cases k with
      | zero => simp [ocol, zc, F, q]; ring
      | succ k =>
        rw [vert (n + 1) (k + 1), ih (k + 1), vert (n + 1) k]
        have a := vert n k; have b := ih k
        simp only [F, qs, Nat.cast_succ] at a b ⊢
        linear_combination -((1 - q n / 2) / 2) * a + ((1 - q k / 2) / 2) * b
  have symm (n k : ℕ) : S n k = S k n := by
    induction n generalizing k with
    | zero => rw [zr, zc]
    | succ n ih => cases k with | zero => rw [zc, zr] | succ k => rw [vert n k, horiz k n, ih (k + 1), ih k]
  intro n k; simpa [S, Nat.mul_comm k n] using symm n k
