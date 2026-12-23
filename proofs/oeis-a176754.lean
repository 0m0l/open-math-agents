import OMAStatements.S_oeis_a176754

/-! The quadratic convolution determines an algebraic power series.
Differentiating a polynomial square identity gives a first-order linear
q15 equation and hence the asserted coefficient recurrence. -/

namespace QuadraticA176754

open OMA.S_oeis_a176754 PowerSeries

private theorem q0 : ∀ n : ℕ, (aList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [aList, q0 (n + 1)]

private theorem q1 (n i : ℕ) (hi : i ≤ n) : (aList n).getD i 0 = a i := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ n ih =>
    rcases hi.lt_or_eq with hs | rfl
    · rcases n with _ | n
      · obtain rfl : i = 0 := by omega
        rfl
      · simp_all [aList, q0]
    · rfl

private theorem q2 (n : ℕ) : a (n + 2) = ∑ p ∈ Finset.range (n+2), a p * a (n+1-p) - 2 := by
  rw [a, aList]
  simp only [List.getD_append_right, q0, le_refl, Nat.sub_self, List.getD_cons_zero, add_left_inj, sub_left_inj]
  exact Finset.sum_congr rfl fun p hp => by
    rw [q1 _ _ (by simp at hp; omega), q1 _ _ (by omega)]

private noncomputable abbrev q3 : PowerSeries ℤ := X
private noncomputable def q4 : PowerSeries ℤ := mk a

private theorem q5 : q4 = 1 + q3 + q3*q4^2 + q3^2*(C (-2)*mk 1) := by
  ext n
  rcases n with _ | _ | n
  · simp [q4, q3, a, aList]
  · simp [coeff_X_pow_mul', coeff_succ_X_mul, q4, a, aList] <;> rfl
  · simp only [map_add, coeff_C_mul, coeff_X, coeff_one, coeff_succ_X_mul,
      coeff_X_pow_mul', q4, coeff_mk, q3]
    simp [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j)]
    linear_combination q2 n

private noncomputable def q6 : PowerSeries ℤ :=
  (1-q3) - C 2 * q3 * (1-q3) * q4

private noncomputable def q7 : PowerSeries ℤ := C 1 + C (-6) * q3^1 + C 5 * q3^2 + C 12 * q3^3 + C (-12) * q3^4

private theorem q8 : q6^2 = q7 := by
  have := q5
  simp only [q6, q7, map_one, map_neg, map_ofNat] at this ⊢
  linear_combination (-4*q3*(1-q3)^2) * this + (-4*q3^3*(1-q3)*-2) * mk_one_mul_one_sub_eq_one ℤ

private theorem q9 (f g : PowerSeries ℤ) :
    d⁄dX ℤ (f*g) = f*d⁄dX ℤ g + g*d⁄dX ℤ f := by
  simpa only [smul_eq_mul] using (PowerSeries.derivative ℤ).leibniz f g

private theorem q10 : d⁄dX ℤ q6 =
    -1 - 2*(1-2*q3)*q4 - 2*q3*(1-q3)*d⁄dX ℤ q4 := by
  simp only [q6, map_sub, Derivation.map_one_eq_zero, derivative_X, q9,
    derivative_C]
  simp only [map_ofNat]
  ring

private theorem q11 : d⁄dX ℤ q7 = -6 + 10 * q3 + 36 * q3^2 + -48 * q3^3 := by
  simp only [q7, map_add, derivative_X, q9, derivative_C, derivative_pow]
  norm_num
  ring

private noncomputable def q12 : PowerSeries ℤ := C (1)*q3^1 + C (-6)*q3^2 + C (5)*q3^3 + C (12)*q3^4 + C (-12)*q3^5
private noncomputable def q13 : PowerSeries ℤ := C (1)*q3^0 + C (-4)*q3^1 + C (5)*q3^2 + C (-6)*q3^3
private noncomputable def q14 : PowerSeries ℤ := C (1)*q3^0 + C (-9)*q3^2 + C (6)*q3^3

private theorem q15 : q12*d⁄dX ℤ q4 + q13*q4 = q14 := by
  have h := congrArg (d⁄dX ℤ) q8
  rw [derivative_pow, q10, q11] at h
  have := q8
  apply mul_left_cancel₀ (show (4 : ℤ⟦X⟧) * (1-q3) ≠ 0 from fun h => by simpa [q3, map_ofNat] using congrArg constantCoeff h)
  simp only [q12, q13, q14, q6, q7, map_one, map_neg, map_ofNat, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h this ⊢
  linear_combination (-(1-q3 - 2*q3*(1-q3)*q4))*h + 2*(-1 - 2*(1-2*q3)*q4 - 2*q3*(1-q3)*d⁄dX ℤ q4)*this

end QuadraticA176754

open QuadraticA176754 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a176754.main := by
  intro n hn
  by_cases hsmall : n < 5
  · interval_cases n <;> decide +kernel
  have h := congrArg (coeff n) q15
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp only [q12, q13, q14, add_mul, mul_assoc, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, q4, coeff_mk] at h
  simp [coeff_X] at h ⊢
  linear_combination h
