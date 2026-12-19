import OMAStatements.S_oeis_a001250
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a001250 PowerSeries

private theorem numerator_const (k : ℕ) :
    constantCoeff (numerator k) = 0 := by
  simp [numerator]

private theorem numerator_linear (k : ℕ) :
    coeff 1 (numerator k) = 0 := by
  simp [numerator, coeff_one_mul, coeff_X_pow]

theorem OMA.solution : type_of% @OMA.S_oeis_a001250.main := by
  rintro ⟨T, Q, hrec, hgen⟩
  have hc (k : ℕ) : constantCoeff (numerator k * Q (k + 1)) = 0 := by
    simp [numerator_const]
  have hl (k : ℕ) : coeff 1 (numerator k * Q (k + 1)) = 0 := by
    simp [coeff_one_mul, numerator_const, numerator_linear]
  have hd : constantCoeff (denominator Q 0) = -2 := by
    norm_num [denominator, hc, map_ofNat]
  have hT0 : constantCoeff (T 0) = 1 := by
    have h := congrArg (constantCoeff (R := ℚ)) (hrec 0)
    simp only [map_mul, map_sub, map_one, map_neg, hd, hc, neg_zero] at h
    linarith
  have hT1 : coeff 1 (T 0) = 0 := by
    have h := congrArg (coeff (R := ℚ) 1) (hrec 0)
    simp only [coeff_one_mul, map_sub, map_one, map_neg, hT0, sub_self,
      zero_add, hd, hl, neg_zero, coeff_one, one_ne_zero, if_false, sub_zero] at h
    linarith
  rw [two_mul] at hgen
  have h := congrArg (coeff (R := ℚ) 1) hgen
  norm_num [coeff_one_mul, generating, count, coeff_one, coeff_zero_eq_constantCoeff_apply,
    coeff_X, hT1] at h
