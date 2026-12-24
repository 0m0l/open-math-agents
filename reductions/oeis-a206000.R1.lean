import OMAStatements.S_oeis_a206000
import Mathlib

/-! The inverse Euler transform is controlled by the logarithmic derivative
of the input series. Möbius inversion separates the principal coefficient
from its proper-divisor error. An upper envelope controls the latter, and
a lower difference estimate controls the principal term. The first twelve
Euler coefficients are calculated from the defining identities.

Original sequence: https://oeis.org/A206000 . Background on the partial
theta leading root: Alan Sokal, https://arxiv.org/abs/1106.1003 . -/

section

open OMA.S_oeis_a206000 PowerSeries

namespace OMA.EulerSeeds

private theorem prod0 (A B : PowerSeries ℚ) : coeff 0 (A*B) = coeff 0 A*coeff 0 B := by
  simp [coeff_mul]

private theorem prod1 (A B : PowerSeries ℚ) : coeff 1 (A*B) = coeff 0 A*coeff 1 B + coeff 1 A*coeff 0 B := by
  have hd : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  simp [coeff_mul,hd]

private theorem prod2 (A B : PowerSeries ℚ) : coeff 2 (A*B) = coeff 0 A*coeff 2 B + coeff 1 A*coeff 1 B + coeff 2 A*coeff 0 B := by
  have hd : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  simp [coeff_mul,hd,add_assoc]

private theorem prod3 (A B : PowerSeries ℚ) : coeff 3 (A*B) = coeff 0 A*coeff 3 B + coeff 1 A*coeff 2 B + coeff 2 A*coeff 1 B + coeff 3 A*coeff 0 B := by
  have hd : Finset.HasAntidiagonal.antidiagonal (3 : ℕ) = {(0,3),(1,2),(2,1),(3,0)} := by decide
  simp [coeff_mul,hd,add_assoc]

theorem leading_initial (A : PowerSeries ℚ) (h : IsLeadingRoot A) :
    coeff 0 A = 1 ∧ coeff 1 A = 1 ∧ coeff 2 A = 2 ∧ coeff 3 A = 4 := by
  obtain ⟨h0,h1,h2,h3⟩ := And.intro (h 0) (And.intro (h 1) (And.intro (h 2) (h 3)))
  norm_num [Finset.sum_range_succ, pow_succ, prod0, prod1, prod2, prod3, coeff_one] at h0 h1 h2 h3
  have H0 : constantCoeff A = 1 := by linarith
  simp [H0] at h1 h2 h3
  have H1 : coeff 1 A = 1 := by linarith
  simp [H1] at h2 h3
  have H2 : coeff 2 A = 2 := by linarith
  simp [H2] at h3
  exact ⟨by simpa [coeff_zero_eq_constantCoeff] using H0,H1,H2,by linarith⟩


theorem inverse_initial (A B : PowerSeries ℚ) (h : IsLeadingRoot A)
    (hb : B = 2 - invOfUnit A 1) :
    constantCoeff B = 1 ∧ coeff 1 B = 1 ∧ coeff 2 B = 1 ∧ coeff 3 B = 1 := by
  obtain ⟨h0,h1,h2,h3⟩ := leading_initial A h
  have hc : constantCoeff A = 1 := by simpa [coeff_zero_eq_constantCoeff] using h0
  have prod : A * B = A + A - 1 := by
    rw [hb,mul_sub,mul_invOfUnit A 1 (by simpa using hc),mul_two]
  have c0 := congrArg (coeff (R := ℚ) 0) prod
  have c1 := congrArg (coeff (R := ℚ) 1) prod
  have c2 := congrArg (coeff (R := ℚ) 2) prod
  have c3 := congrArg (coeff (R := ℚ) 3) prod
  norm_num [prod0,prod1,prod2,prod3,coeff_one,hc,h1,h2,h3] at c0 c1 c2 c3
  have b0 : constantCoeff B = 1 := by linarith
  have b1 : coeff 1 B = 1 := by linarith
  have b2 : coeff 2 B = 1 := by linarith
  exact ⟨b0,b1,b2,by linarith⟩

theorem initial_terms (A B : PowerSeries ℚ) (a : ℕ → ℚ) (h : IsLeadingRoot A)
    (hb : B = 2 - invOfUnit A 1) (he : IsInvEuler B a) :
    a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 0 := by
  obtain ⟨b0,b1,b2,b3⟩ := inverse_initial A B h hb
  have e1 := congrArg (coeff (R := ℚ) 1) he.2
  have e2 := congrArg (coeff (R := ℚ) 2) he.2
  have e3 := congrArg (coeff (R := ℚ) 3) he.2
  have d2 : (2:ℕ).divisors = {1,2} := by decide
  have d3 : (3:ℕ).divisors = {1,3} := by decide
  norm_num [prod0,prod1,prod2,prod3,coeff_derivative,coeff_X,coeff_mk,constantCoeff_mk,
    b0,b1,b2,b3,d2,d3] at e1 e2 e3
  exact ⟨by linarith, by linarith, by linarith⟩


end OMA.EulerSeeds

end

section

open OMA.S_oeis_a206000 PowerSeries

namespace OMA.EulerPrefix


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod0 (A B : PowerSeries ℚ) :
    coeff 0 (A*B) = coeff 0 A * coeff 0 B := by
  simp [coeff_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod1 (A B : PowerSeries ℚ) :
    coeff 1 (A*B) = coeff 0 A * coeff 1 B + coeff 1 A * coeff 0 B := by
  have pairs : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1), (1,0)} := by decide
  simp [coeff_mul, pairs, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod2 (A B : PowerSeries ℚ) :
    coeff 2 (A*B) = coeff 0 A * coeff 2 B + coeff 1 A * coeff 1 B + coeff 2 A * coeff 0 B := by
  have pairs : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2), (1,1), (2,0)} := by decide
  simp [coeff_mul, pairs, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod3 (A B : PowerSeries ℚ) :
    coeff 3 (A*B) = coeff 0 A * coeff 3 B + coeff 1 A * coeff 2 B + coeff 2 A * coeff 1 B + coeff 3 A * coeff 0 B := by
  have pairs : Finset.HasAntidiagonal.antidiagonal (3 : ℕ) = {(0,3), (1,2), (2,1), (3,0)} := by decide
  simp [coeff_mul, pairs, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod4 (A B : PowerSeries ℚ) :
    coeff 4 (A*B) = coeff 0 A * coeff 4 B + coeff 1 A * coeff 3 B + coeff 2 A * coeff 2 B + coeff 3 A * coeff 1 B + coeff 4 A * coeff 0 B := by
  have pairs : Finset.HasAntidiagonal.antidiagonal (4 : ℕ) = {(0,4), (1,3), (2,2), (3,1), (4,0)} := by decide
  simp [coeff_mul, pairs, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod5 (A B : PowerSeries ℚ) :
    coeff 5 (A*B) = coeff 0 A * coeff 5 B + coeff 1 A * coeff 4 B + coeff 2 A * coeff 3 B + coeff 3 A * coeff 2 B + coeff 4 A * coeff 1 B + coeff 5 A * coeff 0 B := by
  have pairs : Finset.HasAntidiagonal.antidiagonal (5 : ℕ) = {(0,5), (1,4), (2,3), (3,2), (4,1), (5,0)} := by decide
  simp [coeff_mul, pairs, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod6 (A B : PowerSeries ℚ) :
    coeff 6 (A*B) = coeff 0 A * coeff 6 B + coeff 1 A * coeff 5 B + coeff 2 A * coeff 4 B + coeff 3 A * coeff 3 B + coeff 4 A * coeff 2 B + coeff 5 A * coeff 1 B + coeff 6 A * coeff 0 B := by
  have pairs : Finset.HasAntidiagonal.antidiagonal (6 : ℕ) = {(0,6), (1,5), (2,4), (3,3), (4,2), (5,1), (6,0)} := by decide
  simp [coeff_mul, pairs, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod7 (A B : PowerSeries ℚ) :
    coeff 7 (A*B) = coeff 0 A * coeff 7 B + coeff 1 A * coeff 6 B + coeff 2 A * coeff 5 B + coeff 3 A * coeff 4 B + coeff 4 A * coeff 3 B + coeff 5 A * coeff 2 B + coeff 6 A * coeff 1 B + coeff 7 A * coeff 0 B := by
  have pairs : Finset.HasAntidiagonal.antidiagonal (7 : ℕ) = {(0,7), (1,6), (2,5), (3,4), (4,3), (5,2), (6,1), (7,0)} := by decide
  simp [coeff_mul, pairs, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod8 (A B : PowerSeries ℚ) :
    coeff 8 (A*B) = coeff 0 A * coeff 8 B + coeff 1 A * coeff 7 B + coeff 2 A * coeff 6 B + coeff 3 A * coeff 5 B + coeff 4 A * coeff 4 B + coeff 5 A * coeff 3 B + coeff 6 A * coeff 2 B + coeff 7 A * coeff 1 B + coeff 8 A * coeff 0 B := by
  have pairs : Finset.HasAntidiagonal.antidiagonal (8 : ℕ) = {(0,8), (1,7), (2,6), (3,5), (4,4), (5,3), (6,2), (7,1), (8,0)} := by decide
  simp [coeff_mul, pairs, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod9 (A B : PowerSeries ℚ) :
    coeff 9 (A*B) = coeff 0 A * coeff 9 B + coeff 1 A * coeff 8 B + coeff 2 A * coeff 7 B + coeff 3 A * coeff 6 B + coeff 4 A * coeff 5 B + coeff 5 A * coeff 4 B + coeff 6 A * coeff 3 B + coeff 7 A * coeff 2 B + coeff 8 A * coeff 1 B + coeff 9 A * coeff 0 B := by
  have pairs : Finset.HasAntidiagonal.antidiagonal (9 : ℕ) = {(0,9), (1,8), (2,7), (3,6), (4,5), (5,4), (6,3), (7,2), (8,1), (9,0)} := by decide
  simp [coeff_mul, pairs, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod10 (A B : PowerSeries ℚ) :
    coeff 10 (A*B) = coeff 0 A * coeff 10 B + coeff 1 A * coeff 9 B + coeff 2 A * coeff 8 B + coeff 3 A * coeff 7 B + coeff 4 A * coeff 6 B + coeff 5 A * coeff 5 B + coeff 6 A * coeff 4 B + coeff 7 A * coeff 3 B + coeff 8 A * coeff 2 B + coeff 9 A * coeff 1 B + coeff 10 A * coeff 0 B := by
  have pairs : Finset.HasAntidiagonal.antidiagonal (10 : ℕ) = {(0,10), (1,9), (2,8), (3,7), (4,6), (5,5), (6,4), (7,3), (8,2), (9,1), (10,0)} := by decide
  simp [coeff_mul, pairs, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod11 (A B : PowerSeries ℚ) :
    coeff 11 (A*B) = coeff 0 A * coeff 11 B + coeff 1 A * coeff 10 B + coeff 2 A * coeff 9 B + coeff 3 A * coeff 8 B + coeff 4 A * coeff 7 B + coeff 5 A * coeff 6 B + coeff 6 A * coeff 5 B + coeff 7 A * coeff 4 B + coeff 8 A * coeff 3 B + coeff 9 A * coeff 2 B + coeff 10 A * coeff 1 B + coeff 11 A * coeff 0 B := by
  have pairs : Finset.HasAntidiagonal.antidiagonal (11 : ℕ) = {(0,11), (1,10), (2,9), (3,8), (4,7), (5,6), (6,5), (7,4), (8,3), (9,2), (10,1), (11,0)} := by decide
  simp [coeff_mul, pairs, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem prod12 (A B : PowerSeries ℚ) :
    coeff 12 (A*B) = coeff 0 A * coeff 12 B + coeff 1 A * coeff 11 B + coeff 2 A * coeff 10 B + coeff 3 A * coeff 9 B + coeff 4 A * coeff 8 B + coeff 5 A * coeff 7 B + coeff 6 A * coeff 6 B + coeff 7 A * coeff 5 B + coeff 8 A * coeff 4 B + coeff 9 A * coeff 3 B + coeff 10 A * coeff 2 B + coeff 11 A * coeff 1 B + coeff 12 A * coeff 0 B := by
  have pairs : Finset.HasAntidiagonal.antidiagonal (12 : ℕ) = {(0,12), (1,11), (2,10), (3,9), (4,8), (5,7), (6,6), (7,5), (8,4), (9,3), (10,2), (11,1), (12,0)} := by decide
  simp [coeff_mul, pairs, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem initial_twelve (A B : PowerSeries ℚ) (a : ℕ → ℚ) (h : IsLeadingRoot A)
    (hb : B = 2 - invOfUnit A 1) (he : IsInvEuler B a) :
    a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 1 ∧ a 4 = 2 ∧ a 5 = 6 ∧ a 6 = 15 ∧ a 7 = 40 ∧ a 8 = 110 ∧ a 9 = 303 ∧ a 10 = 853 ∧ a 11 = 2419 := by
  obtain ⟨h0,hA1,hA2,hA3⟩ := OMA.EulerSeeds.leading_initial A h
  have hA0 : constantCoeff A = 1 := by simpa [coeff_zero_eq_constantCoeff] using h0
  have hA4 : coeff 4 A = 9 := by
    have e := h 4
    norm_num [Finset.sum_range_succ, pow_succ, coeff_one, prod0, prod1, prod2, prod3, prod4, hA0, hA1, hA2, hA3] at e
    linarith only [e]
  have hA5 : coeff 5 A = 21 := by
    have e := h 5
    norm_num [Finset.sum_range_succ, pow_succ, coeff_one, prod0, prod1, prod2, prod3, prod4, prod5, hA0, hA1, hA2, hA3, hA4] at e
    linarith only [e]
  have hA6 : coeff 6 A = 52 := by
    have e := h 6
    norm_num [Finset.sum_range_succ, pow_succ, coeff_one, prod0, prod1, prod2, prod3, prod4, prod5, prod6, hA0, hA1, hA2, hA3, hA4, hA5] at e
    linarith only [e]
  have hA7 : coeff 7 A = 133 := by
    have e := h 7
    norm_num [Finset.sum_range_succ, pow_succ, coeff_one, prod0, prod1, prod2, prod3, prod4, prod5, prod6, prod7, hA0, hA1, hA2, hA3, hA4, hA5, hA6] at e
    linarith only [e]
  have hA8 : coeff 8 A = 351 := by
    have e := h 8
    norm_num [Finset.sum_range_succ, pow_succ, coeff_one, prod0, prod1, prod2, prod3, prod4, prod5, prod6, prod7, prod8, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7] at e
    linarith only [e]
  have hA9 : coeff 9 A = 948 := by
    have e := h 9
    norm_num [Finset.sum_range_succ, pow_succ, coeff_one, prod0, prod1, prod2, prod3, prod4, prod5, prod6, prod7, prod8, prod9, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8] at e
    linarith only [e]
  have hA10 : coeff 10 A = 2610 := by
    have e := h 10
    norm_num [Finset.sum_range_succ, pow_succ, coeff_one, prod0, prod1, prod2, prod3, prod4, prod5, prod6, prod7, prod8, prod9, prod10, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9] at e
    linarith only [e]
  have hA11 : coeff 11 A = 7298 := by
    have e := h 11
    norm_num [Finset.sum_range_succ, pow_succ, coeff_one, prod0, prod1, prod2, prod3, prod4, prod5, prod6, prod7, prod8, prod9, prod10, prod11, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10] at e
    linarith only [e]
  have hA12 : coeff 12 A = 20672 := by
    have e := h 12
    norm_num [Finset.sum_range_succ, pow_succ, coeff_one, prod0, prod1, prod2, prod3, prod4, prod5, prod6, prod7, prod8, prod9, prod10, prod11, prod12, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11] at e
    linarith only [e]
  obtain ⟨hB0,hB1,hB2,hB3⟩ := OMA.EulerSeeds.inverse_initial A B h hb
  have prod : A*B = A+A-1 := by
    rw [hb,mul_sub,mul_invOfUnit A 1 (by simpa using hA0),mul_two]
  have hB4 : coeff 4 B = 2 := by
    have e := congrArg (coeff (R := ℚ) 4) prod
    norm_num [prod4, coeff_one, hA0, hA1, hA2, hA3, hA4, hB0, hB1, hB2, hB3] at e
    linarith only [e]
  have hB5 : coeff 5 B = 4 := by
    have e := congrArg (coeff (R := ℚ) 5) prod
    norm_num [prod5, coeff_one, hA0, hA1, hA2, hA3, hA4, hA5, hB0, hB1, hB2, hB3, hB4] at e
    linarith only [e]
  have hB6 : coeff 6 B = 10 := by
    have e := congrArg (coeff (R := ℚ) 6) prod
    norm_num [prod6, coeff_one, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hB0, hB1, hB2, hB3, hB4, hB5] at e
    linarith only [e]
  have hB7 : coeff 7 B = 25 := by
    have e := congrArg (coeff (R := ℚ) 7) prod
    norm_num [prod7, coeff_one, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hB0, hB1, hB2, hB3, hB4, hB5, hB6] at e
    linarith only [e]
  have hB8 : coeff 8 B = 66 := by
    have e := congrArg (coeff (R := ℚ) 8) prod
    norm_num [prod8, coeff_one, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7] at e
    linarith only [e]
  have hB9 : coeff 9 B = 178 := by
    have e := congrArg (coeff (R := ℚ) 9) prod
    norm_num [prod9, coeff_one, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8] at e
    linarith only [e]
  have hB10 : coeff 10 B = 490 := by
    have e := congrArg (coeff (R := ℚ) 10) prod
    norm_num [prod10, coeff_one, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9] at e
    linarith only [e]
  have hB11 : coeff 11 B = 1370 := by
    have e := congrArg (coeff (R := ℚ) 11) prod
    norm_num [prod11, coeff_one, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10] at e
    linarith only [e]
  have hB12 : coeff 12 B = 3881 := by
    have e := congrArg (coeff (R := ℚ) 12) prod
    norm_num [prod12, coeff_one, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11, hA12, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10, hB11] at e
    linarith only [e]
  obtain ⟨a0,a1,a2⟩ := OMA.EulerSeeds.initial_terms A B a h hb he
  have ds2 : (2 : ℕ).divisors = {1, 2} := by decide
  have ds3 : (3 : ℕ).divisors = {1, 3} := by decide
  have ds4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have ds5 : (5 : ℕ).divisors = {1, 5} := by decide
  have ds6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  have ds7 : (7 : ℕ).divisors = {1, 7} := by decide
  have ds8 : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
  have ds9 : (9 : ℕ).divisors = {1, 3, 9} := by decide
  have ds10 : (10 : ℕ).divisors = {1, 2, 5, 10} := by decide
  have ds11 : (11 : ℕ).divisors = {1, 11} := by decide
  have ds12 : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
  have a3 : a 3 = 1 := by
    have e := congrArg (coeff (R := ℚ) 4) he.2
    norm_num [prod4, coeff_derivative, coeff_X, coeff_mk, constantCoeff_mk, hB0, hB1, hB2, hB3, hB4, ds2, ds3, ds4, a0, a1, a2] at e
    linarith only [e]
  have a4 : a 4 = 2 := by
    have e := congrArg (coeff (R := ℚ) 5) he.2
    norm_num [prod5, coeff_derivative, coeff_X, coeff_mk, constantCoeff_mk, hB0, hB1, hB2, hB3, hB4, hB5, ds2, ds3, ds4, ds5, a0, a1, a2, a3] at e
    linarith only [e]
  have a5 : a 5 = 6 := by
    have e := congrArg (coeff (R := ℚ) 6) he.2
    norm_num [prod6, coeff_derivative, coeff_X, coeff_mk, constantCoeff_mk, hB0, hB1, hB2, hB3, hB4, hB5, hB6, ds2, ds3, ds4, ds5, ds6, a0, a1, a2, a3, a4] at e
    linarith only [e]
  have a6 : a 6 = 15 := by
    have e := congrArg (coeff (R := ℚ) 7) he.2
    norm_num [prod7, coeff_derivative, coeff_X, coeff_mk, constantCoeff_mk, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, ds2, ds3, ds4, ds5, ds6, ds7, a0, a1, a2, a3, a4, a5] at e
    linarith only [e]
  have a7 : a 7 = 40 := by
    have e := congrArg (coeff (R := ℚ) 8) he.2
    norm_num [prod8, coeff_derivative, coeff_X, coeff_mk, constantCoeff_mk, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, ds2, ds3, ds4, ds5, ds6, ds7, ds8, a0, a1, a2, a3, a4, a5, a6] at e
    linarith only [e]
  have a8 : a 8 = 110 := by
    have e := congrArg (coeff (R := ℚ) 9) he.2
    norm_num [prod9, coeff_derivative, coeff_X, coeff_mk, constantCoeff_mk, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, a0, a1, a2, a3, a4, a5, a6, a7] at e
    linarith only [e]
  have a9 : a 9 = 303 := by
    have e := congrArg (coeff (R := ℚ) 10) he.2
    norm_num [prod10, coeff_derivative, coeff_X, coeff_mk, constantCoeff_mk, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, a0, a1, a2, a3, a4, a5, a6, a7, a8] at e
    linarith only [e]
  have a10 : a 10 = 853 := by
    have e := congrArg (coeff (R := ℚ) 11) he.2
    norm_num [prod11, coeff_derivative, coeff_X, coeff_mk, constantCoeff_mk, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10, hB11, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] at e
    linarith only [e]
  have a11 : a 11 = 2419 := by
    have e := congrArg (coeff (R := ℚ) 12) he.2
    norm_num [prod12, coeff_derivative, coeff_X, coeff_mk, constantCoeff_mk, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10, hB11, hB12, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] at e
    linarith only [e]
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩


end OMA.EulerPrefix

end

section

open Finset PowerSeries

namespace OMA.PartialThetaEuler

open OMA.S_oeis_a206000

/-- Coefficients of the logarithmic derivative multiplied by the indeterminate. -/
private noncomputable abbrev ghost (B : PowerSeries ℚ) (n : ℕ) : ℚ :=
  coeff n (invOfUnit B 1 * (X * derivative ℚ B))

theorem weighted_divisor_sum {B : PowerSeries ℚ} {a : ℕ → ℚ} (h : IsInvEuler B a) (n : ℕ) :
    ∑ d ∈ n.divisors, (d:ℚ) * a (d-1) = ghost B n := by
  unfold ghost
  rw [h.2, ← mul_assoc, invOfUnit_mul B 1 (by simpa using h.1), one_mul, coeff_mk]

theorem moebius_inversion {B : PowerSeries ℚ} {a : ℕ → ℚ} (h : IsInvEuler B a) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℚ) * ghost B p.2 =
      (n:ℚ) * a (n-1) := by
  exact (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=fun d ↦ (d:ℚ)*a (d-1))
    (g:=ghost B)).mp (fun m _ ↦ weighted_divisor_sum h m) n hn

/-- The divisor contribution other than the principal term. -/
private noncomputable abbrev errorBudget (B : PowerSeries ℚ) (n : ℕ) : ℚ :=
  ∑ p ∈ (n.divisorsAntidiagonal.erase (1,n)), |ghost B p.2|

theorem moebius_error {B : PowerSeries ℚ} {a : ℕ → ℚ} (h : IsInvEuler B a) {n : ℕ} (hn : 0 < n) :
    |(n:ℚ) * a (n-1) - ghost B n| ≤ errorBudget B n := by
  classical
  let f := fun p : ℕ × ℕ ↦ (ArithmeticFunction.moebius p.1 : ℚ) * ghost B p.2
  have hmem : (1,n) ∈ n.divisorsAntidiagonal := by simp [Nat.mem_divisorsAntidiagonal,hn.ne']
  have htotal : ∑ p ∈ n.divisorsAntidiagonal, f p = (n:ℚ) * a (n-1) := moebius_inversion h hn
  have hsplit := Finset.sum_erase_add _ f hmem
  have hterm : f (1,n) = ghost B n := by simp [f]
  rw [htotal,hterm] at hsplit
  have heq : (n:ℚ) * a (n-1) - ghost B n = ∑ p ∈ n.divisorsAntidiagonal.erase (1,n), f p := by linarith
  rw [heq]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro p _
  have hμ : |(ArithmeticFunction.moebius p.1 : ℚ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
  simpa [f,abs_mul] using mul_le_mul_of_nonneg_right hμ (abs_nonneg (ghost B p.2))


end OMA.PartialThetaEuler

end

section

open Finset

namespace OMA.PartialThetaEuler

/-- A uniform exponential bound on the ghost coefficients pays for every proper divisor. -/
theorem budget_of_four_bound {B : PowerSeries ℚ}
    (bound : ∀ j : ℕ, 0 < j → |ghost B j| ≤ (4:ℚ)^(j-1)) (n : ℕ) :
    errorBudget B n ≤ (2:ℚ)^n := by
  classical
  let s := n.divisorsAntidiagonal.erase (1,n)
  let index := fun p : ℕ × ℕ ↦ p.2-1
  have data {p : ℕ × ℕ} (hp : p ∈ s) : p.1*p.2 = n ∧ 0 < p.2 ∧ 2*p.2 ≤ n := by
    have ha := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_of_mem_erase hp)
    have hy := Nat.right_ne_zero_of_mem_divisorsAntidiagonal (Finset.mem_of_mem_erase hp)
    have hx := Nat.left_ne_zero_of_mem_divisorsAntidiagonal (Finset.mem_of_mem_erase hp)
    have hh : p.1 ≠ 1 := by
      intro h
      have y : p.2=n := by simpa [h] using ha.1
      exact (Finset.ne_of_mem_erase hp) (Prod.ext h y)
    exact ⟨ha.1,by omega,ha.1 ▸ Nat.mul_le_mul_right p.2 (by omega)⟩
  have inj : ∀ p ∈ s, ∀ q ∈ s, index p = index q → p=q := by
    intro p hp q hq he
    obtain ⟨hpn,hp0,_⟩ := data hp
    obtain ⟨hqn,hq0,_⟩ := data hq
    have hy : p.2=q.2 := by dsimp [index] at he; omega
    have hx : p.1=q.1 := by
      rw [← hy] at hqn
      exact Nat.eq_of_mul_eq_mul_right hp0 (hpn.trans hqn.symm)
    exact Prod.ext hx hy
  have sub : s.image index ⊆ range (n/2) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨_,hp0,hp2⟩ := data hp
    simp only [mem_range,index]
    omega
  have geom (m : ℕ) : ∑ j ∈ range m, (4:ℚ)^j ≤ (4:ℚ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [sum_range_succ,pow_succ]; linarith [show (0:ℚ) ≤ 4^m by positivity]
  calc
    errorBudget B n ≤ ∑ p ∈ s, (4:ℚ)^(index p) := sum_le_sum fun p hp ↦ bound _ (data hp).2.1
    _ = ∑ j ∈ s.image index, (4:ℚ)^j := (sum_image inj).symm
    _ ≤ ∑ j ∈ range (n/2), (4:ℚ)^j := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ (4:ℚ)^(n/2) := geom _
    _ = (2:ℚ)^(2*(n/2)) := by rw [pow_mul]; norm_num
    _ ≤ (2:ℚ)^n := pow_le_pow_right₀ (by norm_num) (by omega)


end OMA.PartialThetaEuler

end

section

open OMA.S_oeis_a206000 OMA.PartialThetaEuler

namespace OMA.PartialThetaEuler

theorem double_of_margin {B : PowerSeries ℚ} {a : ℕ → ℚ} (he : IsInvEuler B a)
    {m : ℕ} (hm : 1 ≤ m)
    (gap : 3*(m:ℚ)*(2:ℚ)^(m+1) ≤ (m:ℚ)*ghost B (m+1) - 2*((m:ℚ)+1)*ghost B m)
    (em : errorBudget B m ≤ (2:ℚ)^m) (en : errorBudget B (m+1) ≤ (2:ℚ)^(m+1)) :
    2*a (m-1) ≤ a m := by
  have hm' : (1:ℚ) ≤ m := by exact_mod_cast hm
  have lo := (abs_le.mp ((moebius_error he (n:=m+1) (by omega)).trans en)).1
  have hi := (abs_le.mp ((moebius_error he (n:=m) (by omega)).trans em)).2
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ] at lo gap
  have hp : 0 ≤ (2:ℚ)^m := by positivity
  have hLo := mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ (m:ℚ))
  have hHi := mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ 2*((m:ℚ)+1))
  have residual := mul_nonneg (sub_nonneg.mpr hm') hp
  have h : (m:ℚ)*((m:ℚ)+1)*(2*a (m-1)) ≤ (m:ℚ)*((m:ℚ)+1)*a m := by
    nlinarith only [gap,hLo,hHi,residual]
  exact (le_of_mul_le_mul_left h (by positivity : (0:ℚ) < (m:ℚ)*((m:ℚ)+1)))

theorem convex_of_doubling {a : ℕ → ℚ}
    (seed : (∀ n < 12, 0 ≤ a n) ∧ (∀ n < 10, 2*a (n+1) ≤ a n+a (n+2)))
    (step : ∀ m ≥ 12, 2*a (m-1) ≤ a m) :
    (∀ n, 0 ≤ a n) ∧ ∀ n, 2*a (n+1) ≤ a n+a (n+2) := by
  have pos : ∀ n, 0 ≤ a n := by
    intro n
    induction n with
    | zero => exact seed.1 0 (by decide)
    | succ n ih =>
      by_cases hn : n+1 < 12
      · exact seed.1 _ hn
      · have h := step (n+1) (by omega)
        simp only [Nat.add_sub_cancel] at h
        linarith
  refine ⟨pos, fun n ↦ ?_⟩
  by_cases hn : n < 10
  · exact seed.2 _ hn
  · have h := step (n+2) (by omega)
    rw [show n+2-1=n+1 by omega] at h
    linarith only [h,pos n]


end OMA.PartialThetaEuler

end

section

open PowerSeries OMA.S_oeis_a206000 OMA.PartialThetaEuler

namespace OMA.R_oeis_a206000_R1

/-- A one-sided growth estimate for the principal term in Möbius inversion. -/
def H1 : Prop := ∀ A : PowerSeries ℚ, IsLeadingRoot A → ∀ m : ℕ, 12 ≤ m →
  let B := 2 - invOfUnit A 1
  let g := fun n : ℕ ↦ coeff n (invOfUnit B 1 * (X * derivative ℚ B))
  3*(m:ℚ)*(2:ℚ)^(m+1) ≤ (m:ℚ)*g (m+1) - 2*((m:ℚ)+1)*g m

/-- A separate uniform upper envelope, used only on the proper divisor terms. -/
def H2 : Prop := ∀ A : PowerSeries ℚ, IsLeadingRoot A → ∀ j : ℕ, 0 < j →
  let B := 2 - invOfUnit A 1
  |coeff j (invOfUnit B 1 * (X * derivative ℚ B))| ≤ (4:ℚ)^(j-1)

private abbrev Prefix (a : ℕ → ℚ) : Prop :=
  a 0=1 ∧ a 1=0 ∧ a 2=0 ∧ a 3=1 ∧ a 4=2 ∧ a 5=6 ∧
  a 6=15 ∧ a 7=40 ∧ a 8=110 ∧ a 9=303 ∧ a 10=853 ∧ a 11=2419

theorem seed_bounds {a : ℕ → ℚ} (hs : Prefix a) :
    (∀ n < 12, 0 ≤ a n) ∧ (∀ n < 10, 2*a (n+1) ≤ a n+a (n+2)) := by
  rcases hs with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  constructor <;> intro n hn <;> interval_cases n <;> norm_num at *
  all_goals linarith

theorem transfer (gap : H1) (upper : H2)
    (prefixProof : ∀ A B : PowerSeries ℚ, ∀ a : ℕ → ℚ, IsLeadingRoot A →
      B = 2 - invOfUnit A 1 → IsInvEuler B a → Prefix a) :
    type_of% @OMA.S_oeis_a206000.main := by
  intro A B a hA hB he
  subst B
  apply convex_of_doubling (seed_bounds (prefixProof A _ a hA rfl he))
  intro m hm
  exact double_of_margin he (by omega) (gap A hA _ hm)
    (budget_of_four_bound (upper A hA) m) (budget_of_four_bound (upper A hA) (m+1))


end OMA.R_oeis_a206000_R1

end

namespace OMA.R_oeis_a206000_R1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a206000.main := by
  intro gap upper
  exact transfer gap upper OMA.EulerPrefix.initial_twelve

end OMA.R_oeis_a206000_R1
