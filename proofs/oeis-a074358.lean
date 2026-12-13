import OMAStatements.S_oeis_a074358

open OMA.S_oeis_a074358

open Polynomial in
theorem S (n : ℕ) : (nu (n+3)).coeff 0 = 2*(nu (n+2)).coeff 0 + 2*(nu (n+1)).coeff 0 ∧ a (n+3) = 2*a (n+2) + 2*a (n+1) + 2*(nu (n+1)).coeff 0 := by
  simp [a, nu, mul_coeff_zero, mul_coeff_one, coeff_X_pow]
  ring

theorem R (n : ℕ) : a (n+5) = 4*a (n+4) - 8*a (n+2) - 4*a (n+1) := by
  linarith [S n, S (n+1), S (n+2)]

theorem M (r A : ℝ) (h : r^2 = 2*r+2) (n : ℕ) : r^(n+5)*(A+3*(n+5)) = 4*(r^(n+4)*(A+3*(n+4))) - 8*(r^(n+2)*(A+3*(n+2))) - 4*(r^(n+1)*(A+3*(n+1))) := by
  linear_combination r^(n+1) * ((A+3*(n+1))*(r^2-2*r-2) + 12*r*(r-1)) * h

theorem B : ∀ n, a (n+1) = closed (n+1)
  | 0 | 1 | 2 | 3 => by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    norm_num [a, nu, closed, Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero, Polynomial.coeff_one, Finset.sum_range_succ]
    nlinarith
  | k+4 => by
    rw [R, show k+4+1 = k+5 from rfl]
    push_cast
    rw [B, B, B]
    have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    simp only [closed]
    push_cast
    linear_combination -(M (1+√3) (-9+2*√3) (by linear_combination this) k + M (1-√3) (-9-2*√3) (by linear_combination this) k)/18

open PowerSeries in
theorem G : (2*X^2+2*X-1 : ℤ⟦X⟧)^2 * mk a = 4*X^3*(X+1) := by
  rw [show (2*X^2+2*X-1 : ℤ⟦X⟧)^2 = 1 - C 4*X^1 + C 8*X^3 + C 4*X^4 by norm_num; ring, show (4*X^3*(X+1) : ℤ⟦X⟧) = C 4*X^3 + C 4*X^4 by norm_num; ring]
  ext (_|_|_|_|_|n) <;> simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow] <;> simp [R] <;> ring_nf <;> norm_num [a, nu, Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero, Polynomial.coeff_one, Finset.sum_range_succ]

theorem OMA.solution : type_of% @OMA.S_oeis_a074358.main :=
  ⟨G, fun | n+1, _ => B n, fun | n+5, _ => R n⟩
