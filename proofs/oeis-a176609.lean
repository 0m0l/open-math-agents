import OMAStatements.S_oeis_a176609
import Mathlib

/-!
Proof. `cv`: a (k + 2) = (sum over j of a j * a (k + 1 - j)) + (1), read off from the list
definition (`ll`, `lc`: the list `aList n` has length n + 1 and entries a 0, ..., a n). So the
generating function F satisfies (1 - X) (F - 1 - X F^2) = X (4 - 3 * X), that is
(1 - X) S^2 = 1 - 5 * X - 12 * X ^ 2 + 12 * X ^ 3 for S = 1 - 2 X F. Differentiating and eliminating S^2
gives a first order linear equation for S (S is not a zero divisor), hence one for F with
polynomial coefficients; the recurrence is its coefficient of X^(m+4).
-/
-- Shortened from the merged proof of oeis-a176609.

open PowerSeries OMA.S_oeis_a176609

theorem ll : ∀ n, (aList n).length = n + 1
  | 0 | 1 => rfl
  | n + 2 => by simp [aList, ll (n + 1)]

theorem lc (n i : ℕ) (h : i ≤ n) : (aList n).getD i 0 = a i := by
  induction n with
  | zero => interval_cases i; rfl
  | succ n ih =>
    rcases h.eq_or_lt with rfl | h
    · rfl
    rcases n with _ | n
    · interval_cases i; rfl
    rw [aList, List.getD_append _ _ _ _ (by rw [ll]; omega), ih (by omega)]

theorem cv (k : ℕ) : a (k + 1 + 1) - ∑ j ∈ Finset.range (k + 1 + 1), a j * a (k + 1 - j) = 1 := by
  change (aList (k + 2)).getD (k + 2) 0 - _ = _
  rw [aList, List.getD_append_right _ _ _ _ (by rw [ll])]
  simp only [ll, Nat.sub_self, List.getD_cons_zero, add_sub_right_comm, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_zero fun p hp => ?_, zero_add]
  rw [lc _ _ (by simp at hp; omega), lc _ _ (by omega), sub_self]

theorem OMA.solution : type_of% @OMA.S_oeis_a176609.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : derivative ℤ (OfNat.ofNat k : ℤ⟦X⟧) = 0 :=
    Derivation.map_natCast _ k
  set F : ℤ⟦X⟧ := mk a with hF
  set B : ℤ⟦X⟧ := mk fun n => a (n + 1) - ∑ j ∈ Finset.range (n + 1), a j * a (n - j) with hB
  have e1 : F = 1 + X * (F * F + B) := by
    ext (_ | n)
    · simp [hF, a, aList]
    · rw [map_add, coeff_succ_X_mul, map_add, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [hF, hB]
  have e2 : (1 - X) * B = 4 - 3 * X := by
    simp only [← map_ofNat (C (R := ℤ))]
    ext (_ | _ | n) <;> simp [sub_mul, coeff_succ_X_mul, hB, cv, -eq_intCast] <;> decide
  have hs : (1 - X) * (1 - 2 * X * F) ^ 2 = 1 - 5 * X - 12 * X ^ 2 + 12 * X ^ 3 := by
    linear_combination (-4 * X) * ((1 - X) * e1 + X * e2)
  have f (i : ℕ) : coeff i F = a i := by simp [hF]
  have t (i : ℕ) : coeff i (X * derivative ℤ F) = i * a i := by
    cases i <;> simp [coeff_derivative, hF, mul_comm]
  have hd := congrArg (derivative ℤ) hs
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at hd
  have E : 2 * (1 - X) * (1 - 5 * X - 12 * X ^ 2 + 12 * X ^ 3) * (-2 * F - 2 * (X * derivative ℤ F))
      - ((1 - X) * (-5 - 24 * X + 36 * X ^ 2) + (1 - 5 * X - 12 * X ^ 2 + 12 * X ^ 3)) * (1 - 2 * X * F) = 0 :=
    (mul_eq_zero.1 (by
      linear_combination (1 - 5 * X - 12 * X ^ 2 + 12 * X ^ 3) * hd - (-5 - 24 * X + 36 * X ^ 2) * hs : (1 - 2 * X * F) * _ = 0)).resolve_left
      fun e => by simpa using congrArg constantCoeff e
  simp only [← map_ofNat (C (R := ℤ))] at E
  have c := congrArg (coeff (m + 4)) E
  simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, t, f, coeff_X, -eq_intCast] at c ⊢
  linarith
