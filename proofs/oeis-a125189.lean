import OMAStatements.S_oeis_a125189

namespace OMA.S_oeis_a125189

open PowerSeries

private lemma hz : constantCoeff (radicand - 1) = 0 := by simp [radicand]
private lemma hs : HasSubst (radicand - 1) := HasSubst.of_constantCoeff_zero' hz

private lemma rc : constantCoeff radical = 1 := by
  have z := constantCoeff_subst_eq_zero hz (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp)
  have o : subst (radicand - 1) (1 : Series) = 1 := by rw [← coe_substAlgHom hs, map_one]
  rw [← constantCoeff_eq, subst_sub hs, o, ← radical, map_sub, map_one, sub_eq_zero] at z; exact z

private lemma rs : radical ^ 2 = radicand := by
  let h : Series →ₐ[ℚ] Series := substAlgHom hs
  have h1 : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + X := by
    rw [pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num, binomialSeries_nat, pow_one]
  have s := congrArg h h1
  have hr : h (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) = radical := by simp only [h, radical, coe_substAlgHom]
  rw [map_pow, map_add, map_one, hr, substAlgHom_X hs] at s; linear_combination s

private lemma gi : (X * denominatorFactor) * gf = numeratorHead - radicalFactor * radical := by
  have hd : constantCoeff denominatorFactor ≠ 0 := by
    unfold denominatorFactor
    simp only [map_mul, map_sub, map_add, map_pow, map_one, constantCoeff_X, ← map_ofNat (C (R := ℚ)) 2, constantCoeff_C]
    norm_num
  have h0 : constantCoeff (numeratorHead - radicalFactor * radical) = 0 := by simp [numeratorHead, radicalFactor, rc]
  have hX : X * removeX (numeratorHead - radicalFactor * radical) = numeratorHead - radicalFactor * radical := by
    ext n; cases n with | zero => simp [h0] | succ n => simp [removeX]
  calc _ = (X * removeX (numeratorHead - radicalFactor * radical)) * (denominatorFactor * denominatorFactor⁻¹) := by unfold gf; ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ hd, mul_one, hX]

private lemma dp (f g : Series) : derivative ℚ (f * g) = f * derivative ℚ g + g * derivative ℚ f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private lemma el :
    (2 * radicand * radicalFactor * (X * denominatorFactor)) * derivative ℚ gf +
      (2 * radicand * radicalFactor * derivative ℚ (X * denominatorFactor) -
        2 * radicand * derivative ℚ radicalFactor * (X * denominatorFactor) -
        radicalFactor * derivative ℚ radicand * (X * denominatorFactor)) * gf +
      (-2 * radicand * radicalFactor * derivative ℚ numeratorHead +
        2 * radicand * derivative ℚ radicalFactor * numeratorHead +
        radicalFactor * derivative ℚ radicand * numeratorHead) = 0 := by
  have nd := congrArg (derivative ℚ) gi
  simp only [map_sub] at nd
  rw [dp (X * denominatorFactor) gf, dp radicalFactor radical] at nd
  have rl : 2 * radicand * derivative ℚ radical = derivative ℚ radicand * radical := by
    have h := congrArg (derivative ℚ) rs; rw [derivative_pow] at h; norm_num at h
    linear_combination radical * h + (2 * derivative ℚ radical) * rs.symm
  linear_combination (2 * radicand * radicalFactor) * nd - (radicalFactor ^ 2) * rl -
    (2 * radicand * derivative ℚ radicalFactor + radicalFactor * derivative ℚ radicand) * gi

private lemma od : odeConstant + odeValue * gf + odeDerivative * derivative ℚ gf = 0 := by
  have h : (-4 * (1 + X) : Series) ≠ 0 := by
    intro e; have z := congrArg constantCoeff e
    simp only [map_mul, map_neg, map_add, map_one, constantCoeff_X, add_zero, mul_one, map_zero, ← map_ofNat (C (R := ℚ)) 4, constantCoeff_C] at z
    norm_num at z
  apply mul_left_cancel₀ h; rw [mul_zero]
  have he := el
  have dr : derivative ℚ radicand = -4 * X - 12 * X ^ 3 := by
    unfold radicand
    simp only [map_sub, dp, derivative_one, derivative_pow, derivative_X, mul_one,
      show derivative ℚ (2 : Series) = 0 from (derivative ℚ).map_natCast 2,
      show derivative ℚ (3 : Series) = 0 from (derivative ℚ).map_natCast 3, mul_zero, add_zero]; ring
  have dh : derivative ℚ numeratorHead = -4 * X ^ 3 := by
    simp only [numeratorHead, map_sub, derivative_one, derivative_pow, derivative_X, mul_one]; ring
  have df : derivative ℚ radicalFactor = 2 * (1 + X) := by
    simp only [radicalFactor, derivative_pow, map_add, derivative_one, derivative_X, zero_add, mul_one, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  have dd : derivative ℚ (X * denominatorFactor) = 8 * X ^ 3 + 6 * X ^ 2 + 4 * X - 2 := by
    unfold denominatorFactor
    simp only [dp, derivative_X, map_add, map_sub, derivative_one, derivative_pow,
      show derivative ℚ (2 : Series) = 0 from (derivative ℚ).map_natCast 2, mul_one, mul_zero, add_zero, sub_zero]; ring
  rw [dr, df, dh, dd] at he
  unfold radicand radicalFactor numeratorHead denominatorFactor at he
  unfold odeConstant odeValue odeDerivative
  simp only [map_ofNat, map_one, pow_zero, pow_one, one_mul, mul_one]
  linear_combination he

private lemma cv (c : ℚ) (k n : ℕ) (hn : k ≤ n) : coeff n (C c * X ^ k * gf) = c * a (n - k) := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos hn, a]

private lemma cd (c : ℚ) (k n : ℕ) (hn : k ≤ n + 1) :
    coeff n (C c * X ^ k * derivative ℚ gf) = c * ((n : ℚ) + 1 - k) * a (n + 1 - k) := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hk : k ≤ n
  · rw [if_pos hk, coeff_derivative, Nat.cast_sub hk, ← a, show n - k + 1 = n + 1 - k by omega]; ring
  · rw [if_neg hk, show k = n + 1 by omega]; simp

private lemma rc_ (n : ℕ) (hn : 8 ≤ n) :
    ((n : ℚ) + 1) * a n - 3 * a (n - 1) + (-4 * (n : ℚ) + 5) * a (n - 2) +
      (-2 * (n : ℚ) + 7) * a (n - 3) + 3 * a (n - 4) +
      (4 * (n : ℚ) - 5) * a (n - 5) + (8 * (n : ℚ) - 49) * a (n - 6) +
      3 * (2 * (n : ℚ) - 13) * a (n - 7) + 3 * ((n : ℚ) - 8) * a (n - 8) = 0 := by
  have h := congrArg (coeff (R := ℚ) n) od
  simp (disch := omega) only [odeConstant, odeValue, odeDerivative, add_mul, sub_mul,
    map_add, map_sub, map_zero, cv, cd, coeff_C_mul_X_pow, if_neg] at h
  simp only [show n + 1 - 1 = n by omega, show n + 1 - 3 = n - 2 by omega,
    show n + 1 - 4 = n - 3 by omega, show n + 1 - 6 = n - 5 by omega,
    show n + 1 - 7 = n - 6 by omega, show n + 1 - 8 = n - 7 by omega,
    show n + 1 - 9 = n - 8 by omega, Nat.sub_zero, Nat.cast_one, Nat.cast_ofNat] at h
  linear_combination h

end OMA.S_oeis_a125189

theorem OMA.solution : type_of% @OMA.S_oeis_a125189.main := ⟨OMA.S_oeis_a125189.od, OMA.S_oeis_a125189.rc_⟩
