import OMAStatements.S_oeis_a176964
import Mathlib

/-!
Proof. `cv`: a (k + 2) = (sum over j of a j * a (k + 1 - j)) + (-1 k + (-1)), read off from the
list definition (`ll`, `lc`: the list `aList n` has length n + 1 and entries a 0, ..., a n). So the
generating function F satisfies (1 - X)^2 (F - 1 - X F^2) = X (2 - 5 * X + 2 * X ^ 2), that is
S^2 = P := 1 - 6 * X + X ^ 2 + 16 * X ^ 3 - 8 * X ^ 4 for S = (1 - X) (1 - 2 X F), i.e. T := (S^2 - P)/4
= 0. Differentiating gives T' = 0, and 2 S' T - S T' = (2 P S' - P' S)/4 is a first order linear
equation for F with polynomial coefficients; the recurrence is its coefficient of X^(m+5).
-/

open PowerSeries OMA.S_oeis_a176964 Finset

theorem ll : ∀ n, (aList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [aList, ll (n + 1)]

theorem lc (i n : ℕ) (h : i ≤ n) : (aList n).getD i 0 = a i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    cases n
    cases h
    rfl
    rw [aList, List.getD_append _ _ _ _ (by rw [ll]; omega), ih]

theorem cv k : a (k + 2) - coeff (k + 1) (mk a * mk a) = -1 * k + -1 := by
  rw [a, aList, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp (disch := simp [ll] at * <;> omega) only [ll, lc, List.getD_append_right, Nat.sub_self,
    List.getD_cons_zero, coeff_mk]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a176964.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set F := mk a with hF
  set B := mk fun n => a (n + 1) - coeff n (F * F) with hB
  have e1 : F = 1 + X * (F * F + B) := by
    ext (_ | n) <;> simp [hF, hB, a, aList]
  have e2 : (1 - X) * ((1 - X) * B) = 2 - 5 * X + 2 * X ^ 2 := by
    ext (_ | _ | _ | n) <;>
      simp [← map_ofNat (C (R := ℤ)), sub_mul, mul_sub, hB, hF, cv, -eq_intCast] <;>
      decide
  have hs : (1 - X) ^ 2 * (X * F - 1) * X * F = 4 * X ^ 3 - 2 * X ^ 4 - X := by
    linear_combination -X * ((1 - X) ^ 2 * e1 + X * e2)
  have hd := congrArg (d⁄dX ℤ) hs
  simp [← map_ofNat (C (R := ℤ)), -eq_intCast] at hd
  simp at hd
  have E : 1 + X - 12 * X ^ 2 + 12 * X ^ 3 - 4 * X ^ 4 = (1 - X) * (1 - 6 * X + X ^ 2 + 16 * X ^ 3
      - 8 * X ^ 4) * X * d⁄dX ℤ F + (1 - 5 * X + 9 * X ^ 2 - 9 * X ^ 3) * F := by
    linear_combination (1 - X) * (1 - 2 * X * F) * hd
      + (2 + 4 * F * (1 - 2 * X) + 4 * X * (1 - X) * d⁄dX ℤ F) * hs
  have t i : coeff i (X * d⁄dX ℤ (mk a)) = i * a i := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have c := congrArg (coeff (m + 5)) E
  simp [← map_ofNat (C (R := ℤ)), mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, t, hF, coeff_X,
    -eq_intCast] at c ⊢
  linarith
