import OMAStatements.S_oeis_a177166
import Mathlib

/-!
Proof. `cv`: a (k + 2) = (sum over j of a j * a (k + 1 - j)) + (-1), read off from the list
definition (`ll`, `lc`: the list `aList n` has length n + 1 and entries a 0, ..., a n). So the
generating function F satisfies (1 - X) (F - 1 - X F^2) = X (8 - 9 * X), that is
(1 - X) S^2 = 1 - 5 * X - 28 * X ^ 2 + 36 * X ^ 3 for S = 1 - 2 X F. Differentiating and eliminating S^2
gives a first order linear equation for S (S is not a zero divisor), hence one for F with
polynomial coefficients; the recurrence is its coefficient of X^(m+4).
(Shortened version of the previously merged proof of this problem.)
-/

open PowerSeries OMA.S_oeis_a177166

theorem ll : ∀ n, (aList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [aList, ll (n + 1)]

theorem lc (n i : ℕ) (h : i ≤ n) : (aList n).getD i 0 = a i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rcases n with _ | n
    · cases Nat.le_zero.1 h
      rfl
    · rw [aList, List.getD_append _ _ _ _ (by rw [ll]; omega), ih]

theorem cv (k : ℕ) : a (k + 1 + 1) - ∑ j ∈ Finset.range (k + 1 + 1), a j * a (k + 1 - j) = -1 := by
  change (aList (k + 2)).getD (k + 2) 0 - _ = _
  rw [aList, List.getD_append_right _ _ _ _ (by rw [ll])]
  simp only [ll, Nat.sub_self, List.getD_cons_zero]
  rw [sub_right_comm, sub_eq_neg_self, sub_eq_zero]
  exact Finset.sum_congr rfl fun p hp => by rw [lc _ _ (by simp at hp; omega), lc _ _ (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a177166.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : derivative ℤ (OfNat.ofNat k : ℤ⟦X⟧) = 0 :=
    Derivation.map_natCast _ k
  have q (i : ℕ) : coeff i (mk a * mk a) = ∑ j ∈ Finset.range (i + 1), a j * a (i - j) := by
    simp [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h : (1 - X) * (mk a - 1 - X * (mk a * mk a)) = X * (8 - 9 * X) := by
    simp only [← map_ofNat (C (R := ℤ))]
    ext (_ | _ | _ | n) <;> simp [sub_mul, q, cv, -eq_intCast] <;> decide
  have hs : (1 - X) * (1 - 2 * X * mk a) ^ 2 = 1 - 5 * X - 28 * X ^ 2 + 36 * X ^ 3 := by
    linear_combination (-4 * X) * h
  have t (i : ℕ) : coeff i (X * derivative ℤ (mk a)) = i * a i := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have hd := congrArg (derivative ℤ) hs
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at hd
  have E : (4 - 24 * X - 92 * X ^ 2 + 256 * X ^ 3 - 144 * X ^ 4) * (mk a + X * derivative ℤ (mk a))
      - (4 + 56 * X - 136 * X ^ 2 + 72 * X ^ 3) * (1 - 2 * X * mk a) = 0 :=
    (mul_eq_zero.1 (by
      linear_combination (-5 - 56 * X + 108 * X ^ 2) * hs - (1 - 5 * X - 28 * X ^ 2 + 36 * X ^ 3) * hd : (1 - 2 * X * mk a) * _ = 0)).resolve_left
      fun e => by simpa using congrArg constantCoeff e
  have c := congrArg (coeff (m + 4)) E
  simp [← map_ofNat (C (R := ℤ)), mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, t, coeff_X, -eq_intCast] at c ⊢
  linarith
