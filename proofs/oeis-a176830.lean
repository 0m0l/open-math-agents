import OMAStatements.S_oeis_a176830
import Mathlib

/-! The original formalization in PR #15989 uses the square of the series obtained from
the quadratic convolution. Differentiating that square and eliminating it
gives a linear equation whose coefficients yield Mathar's recurrence. -/
open PowerSeries OMA.S_oeis_a176830

private theorem len : ∀ n, (aList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [aList, len (n + 1)]

private theorem entry (n i : ℕ) (h : i ≤ n) : (aList n).getD i 0 = a i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases h.eq_or_lt with rfl | h'
    · rfl
    rcases n with _ | n
    · obtain rfl : i = 0 := by omega
      rfl
    · rw [aList, List.getD_append _ _ _ _ (by rw [len]; omega)]
      exact ih (by omega)

private theorem conv (k : ℕ) : a (k+1+1) - ∑ j ∈ Finset.range (k+1+1), a j * a (k+1-j) =
    (k : ℤ) + 1 := by
  have e : ∀ j ∈ Finset.range (k+2),
      (aList (k+1)).getD j 0 * (aList (k+1)).getD (k+1-j) 0 = a j * a (k+1-j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [entry _ _ (by omega), entry _ _ (by omega)]
  change (aList (k+2)).getD (k+2) 0 - _ = _
  rw [aList, List.getD_append_right _ _ _ _ (by rw [len])]
  simp only [len, Nat.sub_self, List.getD_cons_zero]
  rw [Finset.sum_congr rfl e]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a176830.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let D := PowerSeries.derivative (R := ℤ)
  have z (k : ℕ) [k.AtLeastTwo] : D (OfNat.ofNat k : ℤ⟦X⟧) = 0 :=
    Derivation.map_natCast _ k
  set F : ℤ⟦X⟧ := mk a
  set B : ℤ⟦X⟧ := mk fun n => a (n+1) - ∑ j ∈ Finset.range (n+1), a j * a (n-j)
  have e1 : F = 1 + X * (F*F + B) := by
    ext (_ | n)
    · simp [F, a, aList]
    · rw [map_add, coeff_succ_X_mul, map_add, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [F, B]
  have e2 : (1-X) * ((1-X) * B) = 3 - 5*X + 3*X^2 := by
    simp only [← map_ofNat (C (R := ℤ))]
    ext (_ | _ | _ | n) <;>
      simp [sub_mul, mul_sub, coeff_succ_X_mul, B, conv, -eq_intCast]
    all_goals decide
  let P : ℤ⟦X⟧ := 1 - 6*X - 3*X^2 + 16*X^3 - 12*X^4
  set S : ℤ⟦X⟧ := (1-X) * (1-2*X*F)
  have hs : S^2 = P := by
    dsimp [S, P]
    linear_combination (-4*X) * ((1-X)^2*e1 + X*e2)
  have hd := congrArg D hs
  simp [D, Derivation.leibniz_pow] at hd
  have E : 2*P*D S - D P*S = 0 := by
    linear_combination S*hd - (2*D S)*hs
  have dS : D S = -(1-2*X*F) + (1-X)*(-2*F - 2*(X*D F)) := by
    simp [D, S, Derivation.leibniz, z]
    ring
  rw [dS] at E
  simp [D, S, P, Derivation.leibniz, Derivation.leibniz_pow, z] at E
  simp only [← map_ofNat (C (R := ℤ))] at E
  have f (i : ℕ) : coeff i F = a i := by simp [F]
  have t (i : ℕ) : coeff i (X*PowerSeries.derivative (R := ℤ) F) = i*a i := by
    cases i <;> simp [coeff_derivative, F, mul_comm]
  have h := congrArg (coeff (m+5)) E
  simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, t, f, coeff_X, -eq_intCast] at h ⊢
  linarith
