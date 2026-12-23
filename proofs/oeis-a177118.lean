import OMAStatements.S_oeis_a177118

/-! The quadratic convolution determines an algebraic power series.
Differentiating a polynomial square identity gives a first-order linear
differential equation and hence the asserted coefficient recurrence. -/

namespace QuadraticA177118

open OMA.S_oeis_a177118 PowerSeries

private theorem prefixLength : ∀ n : ℕ, (aList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [aList, prefixLength (n + 1)]

private theorem prefixCoefficient (n i : ℕ) (hi : i ≤ n) : (aList n).getD i 0 = a i := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ n ih =>
    rcases hi.lt_or_eq with hs | rfl
    · rcases n with _ | n
      · obtain rfl : i = 0 := by omega
        rfl
      · simp_all [aList, prefixLength]
    · rfl

private theorem convRec (n : ℕ) : a (n + 2) = ∑ p ∈ Finset.range (n+2), a p * a (n+1-p) + (-2*n+-4) := by
  rw [a, aList]
  simp only [List.getD_append_right, prefixLength, le_refl, Nat.sub_self, List.getD_cons_zero]
  rw [Finset.sum_congr rfl fun p hp => by
    rw [prefixCoefficient _ _ (by simp at hp; omega), prefixCoefficient (n+1) (n+1-p) (by omega)]]
  ring

private noncomputable abbrev Xz : PowerSeries ℤ := X
private noncomputable def A : PowerSeries ℤ := mk a
private noncomputable def T : PowerSeries ℤ := mk fun n => -2*n+-4

private theorem A_quad : A = 1 + C 4*Xz + Xz*A^2 + Xz^2*T := by
  ext n
  rcases n with _ | _ | n
  · simp [A, Xz, a, aList]
  · simp [coeff_X_pow_mul', coeff_succ_X_mul, A, a, aList] <;> rfl
  · simp only [map_add, coeff_C_mul, coeff_X, coeff_one, coeff_succ_X_mul,
      coeff_X_pow_mul', A, T, coeff_mk, Xz]
    simp [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j)]
    linear_combination convRec n

private theorem T_clear : (1-Xz)^2*T = C (-4) + C (2)*Xz := by
  rw [show (1-Xz)^2*T = T - C 2*(Xz*T) + Xz^2*T by rw [map_ofNat]; ring]
  ext (_ | _ | n) <;> simp only [T, map_add, map_sub, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_zero_X_mul, coeff_mk] <;> norm_num
  ring

private noncomputable def B : PowerSeries ℤ :=
  (1-Xz) - C 2 * Xz * (1-Xz) * A

private noncomputable def G : PowerSeries ℤ := C (1) + C (-6) * Xz^1 + C (-7) * Xz^2 + C (44) * Xz^3 + C (-24) * Xz^4

private theorem squareRelation : B^2 = G := by
  have := A_quad
  have h := T_clear
  simp only [B, G, map_zero, map_one, map_neg, map_ofNat] at this h ⊢
  linear_combination (-4*Xz*(1-Xz)^2) * this + (-4*Xz^3) * h

private theorem derivativeMul (f g : PowerSeries ℤ) :
    d⁄dX ℤ (f*g) = f*d⁄dX ℤ g + g*d⁄dX ℤ f := by
  simpa only [smul_eq_mul] using (PowerSeries.derivative ℤ).leibniz f g

private theorem derivativeB : d⁄dX ℤ B =
    -1 - 2*(1-2*Xz)*A - 2*Xz*(1-Xz)*d⁄dX ℤ A := by
  simp only [B, map_sub, Derivation.map_one_eq_zero, derivative_X, derivativeMul,
    derivative_C]
  simp only [map_ofNat]
  ring

private theorem derivativeG : d⁄dX ℤ G = (-6 : PowerSeries ℤ) + (-14 : PowerSeries ℤ) * Xz^1 + (132 : PowerSeries ℤ) * Xz^2 + (-96 : PowerSeries ℤ) * Xz^3 := by
  simp only [G, map_add, derivative_X, derivativeMul, derivative_C, derivative_pow]
  norm_num
  ring

private noncomputable def P : PowerSeries ℤ := C (1)*Xz^1 + C (-7)*Xz^2 + C (-1)*Xz^3 + C (51)*Xz^4 + C (-68)*Xz^5 + C (24)*Xz^6
private noncomputable def Q : PowerSeries ℤ := C (1)*Xz^0 + C (-5)*Xz^1 + C (9)*Xz^2 + C (-15)*Xz^3 + C (2)*Xz^4
private noncomputable def R : PowerSeries ℤ := C (1)*Xz^0 + C (5)*Xz^1 + C (-33)*Xz^2 + C (35)*Xz^3 + C (-12)*Xz^4

private theorem differential : P*d⁄dX ℤ A + Q*A = R := by
  have h := congrArg (d⁄dX ℤ) squareRelation
  rw [derivative_pow, derivativeB, derivativeG] at h
  have := squareRelation
  apply mul_left_cancel₀ (show ((4 : PowerSeries ℤ)) ≠ 0 from fun h => by simpa [Xz, map_ofNat] using congrArg constantCoeff h)
  simp only [P, Q, R, B, G, map_one, map_neg, map_ofNat, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h this ⊢
  linear_combination (-(1-Xz - 2*Xz*(1-Xz)*A))*h + 2*(-1 - 2*(1-2*Xz)*A - 2*Xz*(1-Xz)*d⁄dX ℤ A)*this

end QuadraticA177118

open QuadraticA177118 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a177118.main := by
  intro n hn
  by_cases hsmall : n < 6
  · interval_cases n <;> decide +kernel
  have h := congrArg (coeff n) differential
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  simp only [P, Q, R, add_mul, mul_assoc, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, A, coeff_mk] at h
  simp [coeff_X] at h ⊢
  linear_combination h
