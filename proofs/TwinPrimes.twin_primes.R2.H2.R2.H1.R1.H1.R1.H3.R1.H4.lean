import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Bound the error and zero sums in the primitive explicit formula and extend the estimate. -/
-- Credit: @ZJU-LAPUTA
-- Adapted Apache-2.0 material from Bombieri-Vinogradov in Lean 0.1.4.
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
def psiCharacterSum (y q : Nat) (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Icc 1 y,
    (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)
end BombieriVinogradov.VaughanMeanValue
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.SiegelWalfisz
def characterChebyshevSum {N : Nat} (x : Nat)
    (chi : DirichletCharacter Complex N) : Complex :=
  BombieriVinogradov.VaughanMeanValue.psiCharacterSum x N chi
def IsExceptionalZero {N : Nat} [NeZero N]
    (c : Real) (chi : DirichletCharacter Complex N) (rho : Complex) : Prop :=
  chi.LFunction rho = 0 ∧ rho.im = 0 ∧ 0 < rho.re ∧ rho.re < 1 ∧
    1 - c / Real.log N < rho.re
def IsExceptionalZeroChoice {N : Nat} [NeZero N]
    (c : Real) (chi : DirichletCharacter Complex N) : Option Complex -> Prop
  | none => ¬ exists rho : Complex, IsExceptionalZero c chi rho
  | some rho => IsExceptionalZero c chi rho
def exceptionalZeroContribution (x : Nat) : Option Complex -> Complex
  | none => 0
  | some beta => (x : Complex) ^ beta / beta
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.ComplexAnalysis
theorem norm_one_div_le_scale_div_of_re_gap
    {c L : Real} (hc : 0 < c) (hL : 0 < L)
    {rho : Complex} (hGap : c / L <= rho.re) :
    norm (1 / rho) <= L / c := by
  have hNormLower : c / L <= norm rho :=
    hGap.trans
      ((le_abs_self rho.re).trans (Complex.abs_re_le_norm rho))
  have hReciprocal : 1 / norm rho <= 1 / (c / L) :=
    one_div_le_one_div_of_le (div_pos hc hL) hNormLower
  have hNormOne : norm (1 : Complex) = 1 := by
    simpa using
      Complex.norm_of_nonneg (show 0 <= (1 : Real) by norm_num)
  calc
    norm (1 / rho) = 1 / norm rho := by
      rw [Complex.norm_div, hNormOne]
    _ <= 1 / (c / L) := hReciprocal
    _ = L / c := one_div_div c L
end BombieriVinogradov.ComplexAnalysis
end
section
namespace BombieriVinogradov.ComplexAnalysis
theorem norm_real_cpow_div_le_exp_gap_mul_reciprocal
    {y delta : Real} (hy : 1 <= y) {s : Complex} (hs : s.re <= 1 - delta) :
    norm ((y : Complex) ^ s / s) <=
      (y * Real.exp (-delta * Real.log y)) * norm ((1 : Complex) / s) := by
  have hyPos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hExponent : Real.log y * s.re <= Real.log y * (1 - delta) :=
    mul_le_mul_of_nonneg_left hs (Real.log_nonneg hy)
  have hPower : norm ((y : Complex) ^ s) <= y * Real.exp (-delta * Real.log y) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hyPos, Real.rpow_def_of_pos hyPos]
    calc
      Real.exp (Real.log y * s.re) <= Real.exp (Real.log y * (1 - delta)) :=
        Real.exp_le_exp.mpr hExponent
      _ = y * Real.exp (-delta * Real.log y) := by
        have hIdentity : Real.log y * (1 - delta) =
            Real.log y + (-delta * Real.log y) := by ring
        rw [hIdentity, Real.exp_add, Real.exp_log hyPos]
  calc
    norm ((y : Complex) ^ s / s) =
        norm ((y : Complex) ^ s) * norm ((1 : Complex) / s) := by
      rw [div_eq_mul_inv, norm_mul, one_div]
    _ <= (y * Real.exp (-delta * Real.log y)) * norm ((1 : Complex) / s) :=
      mul_le_mul_of_nonneg_right hPower (by positivity)
end BombieriVinogradov.ComplexAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem exp_reciprocal_gap_sq_le_exp_linear
    {c D t : Real} (hc : 0 < c) (ht : 0 < t)
    (hD : 0 < D) (hUpper : D <= 4 * t) :
    Real.exp (-(c / D) * t ^ 2) <= Real.exp (-((c / 4) * t)) := by
  have hRatio : c / (4 * t) <= c / D :=
    div_le_div_of_nonneg_left hc.le hD hUpper
  have hProduct := mul_le_mul_of_nonneg_right hRatio (show 0 <= t ^ 2 by positivity)
  have hCancel : c / (4 * t) * t ^ 2 = (c / 4) * t := by field_simp
  rw [hCancel] at hProduct
  apply Real.exp_le_exp.mpr
  linarith
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem pow_mul_exp_neg_le_factorial {u : Real} (hu : 0 <= u) (n : Nat) :
    u ^ n * Real.exp (-u) <= (Nat.factorial n : Real) := by
  have hFactorial : 0 < (Nat.factorial n : Real) :=
    Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hFactorialNe : Ne (Nat.factorial n : Real) 0 := ne_of_gt hFactorial
  have hExpNe : Ne (Real.exp u) 0 := ne_of_gt (Real.exp_pos u)
  have hTaylor := Real.pow_div_factorial_le_exp u hu n
  have hBound := mul_le_mul_of_nonneg_right hTaylor
    (show 0 <= (Nat.factorial n : Real) * Real.exp (-u) by positivity)
  calc
    u ^ n * Real.exp (-u) =
        (u ^ n / (Nat.factorial n : Real)) *
          ((Nat.factorial n : Real) * Real.exp (-u)) := by field_simp
    _ <= Real.exp u * ((Nat.factorial n : Real) * Real.exp (-u)) := hBound
    _ = (Nat.factorial n : Real) := by
      rw [Real.exp_neg]
      field_simp
theorem pow_mul_exp_neg_mul_le_factorial_div_pow
    {a t : Real} (ha : 0 < a) (ht : 0 <= t) (n : Nat) :
    t ^ n * Real.exp (-(a * t)) <= (Nat.factorial n : Real) / a ^ n := by
  have hPower : 0 < a ^ n := pow_pos ha n
  have hPowerNe : Ne (a ^ n) 0 := ne_of_gt hPower
  have hScaled := pow_mul_exp_neg_le_factorial (show 0 <= a * t by positivity) n
  have hBound := mul_le_mul_of_nonneg_right hScaled
    (show 0 <= 1 / a ^ n by positivity)
  calc
    t ^ n * Real.exp (-(a * t)) =
        ((a * t) ^ n * Real.exp (-(a * t))) * (1 / a ^ n) := by
      rw [mul_pow]
      field_simp
    _ <= (Nat.factorial n : Real) * (1 / a ^ n) := hBound
    _ = (Nat.factorial n : Real) / a ^ n := by ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem pow_mul_exp_neg_le_factorial_div_pow_mul_exp
    {a b t : Real} (ha : 0 < a) (hRate : 2 * a <= b)
    (ht : 0 <= t) (n : Nat) :
    t ^ n * Real.exp (-(b * t)) <=
      ((Nat.factorial n : Real) / a ^ n) * Real.exp (-(a * t)) := by
  have hTaylor := pow_mul_exp_neg_mul_le_factorial_div_pow ha ht n
  have hSplit : Real.exp (-(b * t)) =
      Real.exp (-(a * t)) * Real.exp (-((b - a) * t)) := by
    rw [<- Real.exp_add]
    congr 1
    ring
  have hDecay : Real.exp (-((b - a) * t)) <= Real.exp (-(a * t)) := by
    apply Real.exp_le_exp.mpr
    have hMul := mul_le_mul_of_nonneg_right hRate ht
    linarith
  calc
    t ^ n * Real.exp (-(b * t)) =
        (t ^ n * Real.exp (-(a * t))) * Real.exp (-((b - a) * t)) := by
      rw [hSplit]
      ring
    _ <= ((Nat.factorial n : Real) / a ^ n) * Real.exp (-((b - a) * t)) :=
      mul_le_mul_of_nonneg_right hTaylor (Real.exp_pos _).le
    _ <= ((Nat.factorial n : Real) / a ^ n) * Real.exp (-(a * t)) :=
      mul_le_mul_of_nonneg_left hDecay (by positivity)
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem exp_reciprocal_gap_mul_sq_le_exp
    {K x c D H t a : Real} (hK : 0 <= K) (hx : 0 <= x)
    (hc : 0 < c) (ha : 0 < a) (hRate : 2 * a <= c / 4)
    (ht : 0 < t) (hD : 0 < D) (hDUpper : D <= 4 * t)
    (hH : 0 <= H) (hHUpper : H <= 4 * t) :
    K * (x * Real.exp (-(c / D) * t ^ 2)) * H ^ 2 <=
      (32 * K / a ^ 2) * (x * Real.exp (-(a * t))) := by
  have hGap := exp_reciprocal_gap_sq_le_exp_linear hc ht hD hDUpper
  have hSquare : H ^ 2 <= 16 * t ^ 2 := by
    calc
      H ^ 2 <= (4 * t) ^ 2 := sq_le_sq' (by linarith) hHUpper
      _ = 16 * t ^ 2 := by ring
  have hPolynomial : t ^ 2 * Real.exp (-((c / 4) * t)) <=
      (2 / a ^ 2) * Real.exp (-(a * t)) := by
    simpa using (pow_mul_exp_neg_le_factorial_div_pow_mul_exp ha hRate ht.le 2)
  calc
    K * (x * Real.exp (-(c / D) * t ^ 2)) * H ^ 2 <=
        K * (x * Real.exp (-(c / D) * t ^ 2)) * (16 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hSquare (by positivity)
    _ <= K * (x * Real.exp (-((c / 4) * t))) * (16 * t ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGap hx) hK)
        (by positivity)
    _ = (16 * K * x) * (t ^ 2 * Real.exp (-((c / 4) * t))) := by ring
    _ <= (16 * K * x) * ((2 / a ^ 2) * Real.exp (-(a * t))) :=
      mul_le_mul_of_nonneg_left hPolynomial (by positivity)
    _ = (32 * K / a ^ 2) * (x * Real.exp (-(a * t))) := by ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sqrtLog_height_bounds {x : Real} (hx : 3 <= x) :
    And (1 <= Real.sqrt (Real.log x))
      (And ((Real.sqrt (Real.log x)) ^ 2 = Real.log x)
        (And (2 <= Real.exp (Real.sqrt (Real.log x)))
          (Real.exp (Real.sqrt (Real.log x)) <= x))) := by
  have hxPos : 0 < x := by linarith
  have hLogThree : (1 : Real) <= Real.log 3 := by
    have h := Real.le_log_one_add_of_nonneg (x := (2 : Real)) (by norm_num)
    norm_num at h
    exact h
  have hLogOne : 1 <= Real.log x :=
    hLogThree.trans (Real.log_le_log (by norm_num) hx)
  have hLogNonneg : 0 <= Real.log x := zero_le_one.trans hLogOne
  have hRootOne : 1 <= Real.sqrt (Real.log x) := by
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt hLogOne)
  have hSquare : (Real.sqrt (Real.log x)) ^ 2 = Real.log x :=
    Real.sq_sqrt hLogNonneg
  have hRootLe : Real.sqrt (Real.log x) <= Real.log x := by
    have hMul := mul_le_mul_of_nonneg_left hRootOne
      (show 0 <= Real.sqrt (Real.log x) by linarith)
    nlinarith
  have hLower : 2 <= Real.exp (Real.sqrt (Real.log x)) := by
    have h := Real.add_one_le_exp (Real.sqrt (Real.log x))
    linarith
  have hUpper : Real.exp (Real.sqrt (Real.log x)) <= x := by
    calc
      Real.exp (Real.sqrt (Real.log x)) <= Real.exp (Real.log x) :=
        Real.exp_le_exp.mpr hRootLe
      _ = x := Real.exp_log hxPos
  exact And.intro hRootOne (And.intro hSquare (And.intro hLower hUpper))
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem log_ceil_exp_add_two_le_three_mul {t : Real} (ht : 1 <= t) :
    Real.log (((Nat.ceil (Real.exp t) : Nat) : Real) + 2) <= 3 * t := by
  have hExpPos : 0 < Real.exp t := Real.exp_pos t
  have hExpOne : 1 <= Real.exp t := by
    have h := Real.add_one_le_exp t
    linarith
  have hCeil : ((Nat.ceil (Real.exp t) : Nat) : Real) < Real.exp t + 1 :=
    Nat.ceil_lt_add_one hExpPos.le
  have hArg : ((Nat.ceil (Real.exp t) : Nat) : Real) + 2 <= 4 * Real.exp t := by
    linarith
  have hArgPos : 0 < ((Nat.ceil (Real.exp t) : Nat) : Real) + 2 := by
    have h : (0 : Real) <= ((Nat.ceil (Real.exp t) : Nat) : Real) :=
      Nat.cast_nonneg (Nat.ceil (Real.exp t))
    linarith
  have hLogTwo : Real.log (2 : Real) <= 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (2 : Real)) (by norm_num)
    norm_num at h
    exact h
  have hLogFour : Real.log (4 : Real) = Real.log (2 : Real) + Real.log (2 : Real) := by
    calc
      Real.log (4 : Real) = Real.log ((2 : Real) * 2) := by norm_num
      _ = Real.log (2 : Real) + Real.log (2 : Real) :=
        Real.log_mul (by norm_num) (by norm_num)
  have hLogProduct : Real.log ((4 : Real) * Real.exp t) = Real.log 4 + t := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hExpPos), Real.log_exp]
  have hLog := Real.log_le_log hArgPos hArg
  rw [hLogProduct, hLogFour] at hLog
  linarith
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem sqrtLogHeight_log_scales {N x : Nat} (hN : 3 <= N) (hx : 3 <= x)
    (hModulus : (N : Real) <= Real.exp (Real.sqrt (Real.log x))) :
    And (Real.log N + Real.log (Real.exp (Real.sqrt (Real.log x)) + 2) <=
      4 * Real.sqrt (Real.log x))
      (Real.log N +
        Real.log (((Nat.ceil (Real.exp (Real.sqrt (Real.log x))) : Nat) : Real) + 2) <=
          4 * Real.sqrt (Real.log x)) := by
  have hxReal : (3 : Real) <= (x : Real) := Nat.cast_le.mpr hx
  have hNReal : (3 : Real) <= (N : Real) := Nat.cast_le.mpr hN
  have hNPos : 0 < (N : Real) := by linarith
  have hRoot := (BombieriVinogradov.RealAnalysis.sqrtLog_height_bounds hxReal).1
  have hCeilLog := BombieriVinogradov.RealAnalysis.log_ceil_exp_add_two_le_three_mul hRoot
  have hModulusLog : Real.log N <= Real.sqrt (Real.log x) := by
    have h := Real.log_le_log hNPos hModulus
    simpa only [Real.log_exp] using h
  have hRound := Nat.le_ceil (Real.exp (Real.sqrt (Real.log x)))
  have hHeightPos : 0 < Real.exp (Real.sqrt (Real.log x)) :=
    Real.exp_pos (Real.sqrt (Real.log x))
  have hHeightLog :
      Real.log (Real.exp (Real.sqrt (Real.log x)) + 2) <=
        Real.log (((Nat.ceil (Real.exp (Real.sqrt (Real.log x))) : Nat) : Real) + 2) := by
    apply Real.log_le_log (by linarith)
    linarith
  exact And.intro (by linarith) (by linarith)
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem selectedZeroSumScale_le_exp
    {K c a : Real} (hK : 0 <= K) (hc : 0 < c) (ha : 0 < a)
    (hRate : 2 * a <= c / 4) {N x : Nat} (hN : 3 <= N) (hx : 3 <= x)
    (hModulus : (N : Real) <= Real.exp (Real.sqrt (Real.log x))) :
    K * ((x : Real) * Real.exp
      (-(c / (Real.log N + Real.log (Real.exp (Real.sqrt (Real.log x)) + 2))) *
        Real.log x)) *
      (Real.log N +
        Real.log (((Nat.ceil (Real.exp (Real.sqrt (Real.log x))) : Nat) : Real) + 2)) ^ 2 <=
      (32 * K / a ^ 2) * ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
  let t : Real := Real.sqrt (Real.log x)
  let T : Real := Real.exp t
  let D : Real := Real.log N + Real.log (T + 2)
  let H : Real := Real.log N + Real.log (((Nat.ceil T : Nat) : Real) + 2)
  change K * ((x : Real) * Real.exp (-(c / D) * Real.log x)) * H ^ 2 <=
    (32 * K / a ^ 2) * ((x : Real) * Real.exp (-(a * t)))
  have hxReal : (3 : Real) <= (x : Real) := Nat.cast_le.mpr hx
  have hNReal : (3 : Real) <= (N : Real) := Nat.cast_le.mpr hN
  have hGeometry := BombieriVinogradov.RealAnalysis.sqrtLog_height_bounds hxReal
  have htOne : 1 <= t := hGeometry.1
  have hSquare : t ^ 2 = Real.log x := hGeometry.2.1
  have hBounds : And (D <= 4 * t) (H <= 4 * t) := by
    simpa only [D, H, T, t] using sqrtLogHeight_log_scales hN hx hModulus
  have hLogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hTPos : 0 < T := Real.exp_pos t
  have hLogT : 0 <= Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hCeilNonneg : (0 : Real) <= ((Nat.ceil T : Nat) : Real) :=
    Nat.cast_nonneg (Nat.ceil T)
  have hLogCeil : 0 <= Real.log (((Nat.ceil T : Nat) : Real) + 2) :=
    Real.log_nonneg (by linarith)
  have hD : 0 < D := by
    dsimp [D]
    linarith
  have hH : 0 <= H := by
    dsimp [H]
    linarith
  have hEstimate := BombieriVinogradov.RealAnalysis.exp_reciprocal_gap_mul_sq_le_exp
    hK (Nat.cast_nonneg x) hc ha hRate (show 0 < t by linarith)
      hD hBounds.1 hH hBounds.2
  calc
    K * ((x : Real) * Real.exp (-(c / D) * Real.log x)) * H ^ 2 =
        K * ((x : Real) * Real.exp (-(c / D) * t ^ 2)) * H ^ 2 := by rw [hSquare]
    _ <= (32 * K / a ^ 2) * ((x : Real) * Real.exp (-(a * t))) := hEstimate
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem three_le_level_of_ne_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ≠ 1) : 3 ≤ N := by
  by_contra hN
  have hNle : N ≤ 2 := by omega
  interval_cases N
  · exact (NeZero.ne 0) rfl
  · exact hchi (Subsingleton.elim _ _)
  · apply hchi
    ext x
    have hx : x = 1 := Subsingleton.elim _ _
    subst x
    simp
theorem primitiveCharacter_ne_one_of_ne_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter, hprimitive]
  simp
theorem conductor_le_level {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) : chi.conductor ≤ N :=
  Nat.le_of_dvd (NeZero.pos N) chi.conductor_dvd_level
end BombieriVinogradov.DirichletCharacter
end
section
open Set
namespace BombieriVinogradov.SiegelWalfisz
theorem rpow_sub_one_div_le_quarterPower_mul_log
    {x delta : Real} (hx : 1 <= x) (hdeltaPos : 0 < delta)
    (hdeltaUpper : delta <= (1 / 4 : Real)) :
    (x ^ delta - 1) / delta <= x ^ (1 / 4 : Real) * Real.log x := by
  have hxPos : 0 < x := zero_lt_one.trans_le hx
  have hlogNonneg : 0 <= Real.log x := Real.log_nonneg hx
  have hderiv (t : Real) (ht : (Set.Icc 0 delta) t) :
      HasDerivWithinAt (fun u : Real => x ^ u)
        (Real.log x * x ^ t) (Set.Icc 0 delta) t := by
    simpa using ((hasDerivAt_id t).const_rpow hxPos).hasDerivWithinAt
  have hbound (t : Real) (ht : (Set.Icc 0 delta) t) :
      norm (Real.log x * x ^ t) <= x ^ (1 / 4 : Real) * Real.log x := by
    have hpow : x ^ t <= x ^ (1 / 4 : Real) :=
      Real.rpow_le_rpow_of_exponent_le hx (ht.2.trans hdeltaUpper)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hlogNonneg (Real.rpow_nonneg hxPos.le t))]
    calc
      Real.log x * x ^ t <= Real.log x * x ^ (1 / 4 : Real) :=
        mul_le_mul_of_nonneg_left hpow hlogNonneg
      _ = x ^ (1 / 4 : Real) * Real.log x := mul_comm _ _
  have hmv :=
    (convex_Icc 0 delta).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound (left_mem_Icc.mpr hdeltaPos.le)
        (right_mem_Icc.mpr hdeltaPos.le)
  have hxpow : 1 <= x ^ delta := Real.one_le_rpow hx hdeltaPos.le
  rw [Real.rpow_zero, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hxpow), Real.norm_eq_abs,
    sub_zero, abs_of_nonneg hdeltaPos.le] at hmv
  refine le_of_mul_le_mul_right ?_ hdeltaPos
  simpa [div_eq_mul_inv, hdeltaPos.ne', mul_assoc, mul_comm] using hmv
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_reflectedCpowDifferenceQuotient_le
    {x : Real} (hx : 1 <= x) {beta : Complex}
    (hBetaIm : beta.im = 0) (hBetaLower : (3 / 4 : Real) <= beta.re)
    (hBetaUpper : beta.re < 1) :
    norm (((x : Complex) ^ (1 - beta) - 1) / (1 - beta)) <=
      x ^ (1 / 4 : Real) * Real.log x := by
  have hDeltaPos : 0 < 1 - beta.re := sub_pos.mpr hBetaUpper
  have hDeltaUpper : 1 - beta.re <= (1 / 4 : Real) := by
    linarith
  have hExponent : 1 - beta = ((1 - beta.re : Real) : Complex) := by
    apply Complex.ext <;> simp [hBetaIm]
  have hQuotient :
      ((x : Complex) ^ (1 - beta) - 1) / (1 - beta) =
        (((x ^ (1 - beta.re) - 1) / (1 - beta.re) : Real) : Complex) := by
    rw [hExponent]
    rw [Eq.symm (Complex.ofReal_cpow (zero_le_one.trans hx) (1 - beta.re))]
    norm_num
  have hOneLe : 1 <= x ^ (1 - beta.re) :=
    Real.one_le_rpow hx hDeltaPos.le
  rw [hQuotient, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hOneLe) hDeltaPos.le)]
  exact rpow_sub_one_div_le_quarterPower_mul_log hx hDeltaPos hDeltaUpper
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov
theorem exists_primeFactor_pow_with_log_bound
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    exists p k : Nat, And ((N.primeFactors : Set Nat) p)
      (And (0 < k) (And (k <= Nat.log 2 x) (n = p ^ k))) := by
  have hWitness := (isPrimePow_nat_iff_bounded_log n).mp hPrimePow
  let k : Nat := hWitness.choose
  have hkBound : k <= Nat.log 2 n := hWitness.choose_spec.1
  have hkPos : 0 < k := hWitness.choose_spec.2.1
  have hPrimeWitness : exists p : Nat,
      And (p <= n) (And (n = p ^ k) (Nat.Prime p)) := hWitness.choose_spec.2.2
  let p : Nat := hPrimeWitness.choose
  have hPower : n = p ^ k := hPrimeWitness.choose_spec.2.1
  have hPrime : Nat.Prime p := hPrimeWitness.choose_spec.2.2
  have hDiv : Dvd.dvd p N := by
    by_cases h : Dvd.dvd p N
    case pos => exact h
    case neg =>
      have hCoprime : Nat.Coprime p N := hPrime.coprime_iff_not_dvd.mpr h
      have hPowerCoprime : Nat.Coprime (p ^ k) N := hCoprime.pow_left k
      have hNCoprime : Nat.Coprime n N := by
        rw [hPower]
        exact hPowerCoprime
      exact False.elim (hBad hNCoprime)
  have hpMem : (N.primeFactors : Set Nat) p :=
    Nat.mem_primeFactors.mpr (And.intro hPrime (And.intro hDiv hN))
  have hLogMono : Nat.log 2 n <= Nat.log 2 x := Nat.log_mono_right hn
  exact Exists.intro p (Exists.intro k
    (And.intro hpMem (And.intro hkPos (And.intro (hkBound.trans hLogMono) hPower))))
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem badPrimePower_dvd_level_pow_log
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    Dvd.dvd n (N ^ Nat.log 2 x) := by
  have hWitness := exists_primeFactor_pow_with_log_bound hN hn hBad hPrimePow
  let p : Nat := hWitness.choose
  let k : Nat := hWitness.choose_spec.choose
  have hData := hWitness.choose_spec.choose_spec
  have hDiv : Dvd.dvd p N := (Nat.mem_primeFactors.mp hData.1).2.1
  have hExponent : k <= Nat.log 2 x := hData.2.2.1
  have hPower : n = p ^ k := hData.2.2.2
  have hPowerDiv : Dvd.dvd (p ^ k) (N ^ Nat.log 2 x) :=
    pow_dvd_pow_of_dvd_of_le hDiv hExponent
  rw [hPower]
  exact hPowerDiv
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem nonCoprimeMangoldtSum_le_natLog_mul_log
    {N : Nat} (hN : Ne N 0) (x : Nat) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        (Nat.log 2 x : Real) * Real.log N := by
  classical
  let s : Finset Nat := (Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N))
  have hPowerNe : Ne (N ^ Nat.log 2 x) 0 := pow_ne_zero _ hN
  have hCover : forall n : Nat,
      (s.filter (fun m => Ne (ArithmeticFunction.vonMangoldt m) 0) : Set Nat) n ->
        ((N ^ Nat.log 2 x).divisors : Set Nat) n := by
    intro n hn
    have hNonzeroData :
        And ((s : Set Nat) n) (Ne (ArithmeticFunction.vonMangoldt n) 0) :=
      (Finset.mem_filter (s := s) (a := n)
        (p := fun m : Nat => Ne (ArithmeticFunction.vonMangoldt m) 0)).mp hn
    have hBadData :
        And ((Finset.Icc 1 x : Set Nat) n) (Not (Nat.Coprime n N)) :=
      (Finset.mem_filter (s := Finset.Icc 1 x) (a := n)
        (p := fun m : Nat => Not (Nat.Coprime m N))).mp hNonzeroData.1
    have hnLe : n <= x := (Finset.mem_Icc.mp hBadData.1).2
    have hDiv := badPrimePower_dvd_level_pow_log hN hnLe hBadData.2
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hNonzeroData.2)
    exact Nat.mem_divisors.mpr (And.intro hDiv hPowerNe)
  change Finset.sum s ArithmeticFunction.vonMangoldt <= _
  calc
    Finset.sum s ArithmeticFunction.vonMangoldt =
        Finset.sum (s.filter (fun n => Ne (ArithmeticFunction.vonMangoldt n) 0))
          ArithmeticFunction.vonMangoldt :=
      (Finset.sum_filter_ne_zero s).symm
    _ <= Finset.sum (N ^ Nat.log 2 x).divisors ArithmeticFunction.vonMangoldt :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((N ^ Nat.log 2 x : Nat) : Real) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 x : Real) * Real.log N := by
      rw [Nat.cast_pow, Real.log_pow]
end BombieriVinogradov
end
section
namespace BombieriVinogradov.RealAnalysis
theorem natLog_two_le_real_log_div {x : Nat} (hx : 0 < x) :
    (Nat.log 2 x : Real) <= Real.log x / Real.log (2 : Real) := by
  have hxNe : Ne x 0 := by omega
  have hPower : 2 ^ Nat.log 2 x <= x := Nat.pow_log_le_self 2 hxNe
  have hRaw : ((2 ^ Nat.log 2 x : Nat) : Real) <= (x : Real) :=
    Nat.cast_le.mpr hPower
  norm_num only [Nat.cast_pow] at hRaw
  have hLogPower : Real.log ((2 : Real) ^ Nat.log 2 x) <= Real.log x :=
    Real.log_le_log (by positivity) hRaw
  rw [Real.log_pow] at hLogPower
  have hLogTwo : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hLogTwoNe : Ne (Real.log (2 : Real)) 0 := by linarith
  have hCancel :
      (Real.log x / Real.log (2 : Real)) * Real.log (2 : Real) = Real.log x := by
    field_simp [hLogTwoNe]
  nlinarith
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov
theorem nonCoprimeMangoldtSum_le_log_mul_log
    {N x : Nat} (hN : Ne N 0) (hx : 0 < x) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  calc
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt <=
          (Nat.log 2 x : Real) * Real.log N :=
      nonCoprimeMangoldtSum_le_natLog_mul_log hN x
    _ <= (Real.log x / Real.log (2 : Real)) * Real.log N :=
      mul_le_mul_of_nonneg_right (RealAnalysis.natLog_two_le_real_log_div hx)
        (Real.log_natCast_nonneg N)
    _ = Real.log N * Real.log x / Real.log (2 : Real) := by ring
end BombieriVinogradov
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem natCast_sub_primitiveCharacter_eq {N : Nat}
    (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor) =
      if Nat.Coprime n N then 0
      else -chi.primitiveCharacter (n : ZMod chi.conductor) := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    have hInt := chi.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr h)
    have hNat :
        chi.primitiveCharacter (n : ZMod chi.conductor) = chi (n : ZMod N) := by
      simpa only [Int.cast_natCast] using hInt
    rw [hNat]
    ring
  case neg =>
    rw [if_neg h]
    have hZero : chi (n : ZMod N) = 0 :=
      chi.map_nonunit (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
    rw [hZero]
    ring
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem norm_mangoldt_mul_natCast_sub_primitive_le
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    norm ((ArithmeticFunction.vonMangoldt n : Complex) *
      (chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n := by
  rw [natCast_sub_primitiveCharacter_eq]
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h, if_pos h]
    simp only [mul_zero, norm_zero, le_refl]
  case neg =>
    simp only [h, if_false]
    rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (chi.primitiveCharacter.norm_le_one n)
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.VaughanMeanValue
theorem norm_psiCharacterSum_sub_primitive_le_mangoldt
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (x : Nat) :
    norm (psiCharacterSum x N chi -
      psiCharacterSum x chi.conductor chi.primitiveCharacter) <=
        Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
          ArithmeticFunction.vonMangoldt := by
  classical
  unfold psiCharacterSum
  rw [<- Finset.sum_sub_distrib]
  calc
    norm (Finset.sum (Finset.Icc 1 x) (fun n =>
        (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
          (ArithmeticFunction.vonMangoldt n : Complex) *
            chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        Finset.sum (Finset.Icc 1 x) (fun n => norm
          ((ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
            (ArithmeticFunction.vonMangoldt n : Complex) *
              chi.primitiveCharacter (n : ZMod chi.conductor))) := norm_sum_le _ _
    _ <= Finset.sum (Finset.Icc 1 x) (fun n =>
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [<- mul_sub]
      exact DirichletCharacter.norm_mangoldt_mul_natCast_sub_primitive_le chi n
    _ = Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : Nat.Coprime n N
      case pos =>
        have hh : Not (Not (Nat.Coprime n N)) := fun hn => hn h
        rw [if_pos h, if_neg hh]
      case neg => rw [if_neg h, if_pos h]
end BombieriVinogradov.VaughanMeanValue
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_characterChebyshevSum_sub_primitive_le
    {N x : Nat} (hN : Ne N 0) (chi : _root_.DirichletCharacter Complex N)
    (hx : 0 < x) :
    norm (characterChebyshevSum x chi -
      characterChebyshevSum x chi.primitiveCharacter) <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  change norm (VaughanMeanValue.psiCharacterSum x N chi -
    VaughanMeanValue.psiCharacterSum x chi.conductor chi.primitiveCharacter) <= _
  exact (VaughanMeanValue.norm_psiCharacterSum_sub_primitive_le_mangoldt chi x).trans
    (nonCoprimeMangoldtSum_le_log_mul_log hN hx)
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_one_div_le_four_thirds_of_three_quarters_le_re
    {beta : Complex} (hLower : (3 / 4 : Real) <= beta.re) :
    norm ((1 : Complex) / beta) <= (4 / 3 : Real) := by
  have hGap : (3 / 4 : Real) / 1 <= beta.re := by
    simpa only [div_one] using hLower
  calc
    norm ((1 : Complex) / beta) <= (1 : Real) / (3 / 4) :=
      BombieriVinogradov.ComplexAnalysis.norm_one_div_le_scale_div_of_re_gap
        (by norm_num) (by norm_num) hGap
    _ = (4 / 3 : Real) := by norm_num
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.RealAnalysis
theorem exists_positive_small_decay_rate {c : Real} (hc : 0 < c) :
    exists a : Real, And (0 < a)
      (And (a <= (1 / 2 : Real)) (2 * a <= c / 4)) := by
  refine Exists.intro (min (c / 8) (1 / 2 : Real))
    (And.intro (by positivity) (And.intro (min_le_right _ _) ?_))
  have h := min_le_left (c / 8) (1 / 2 : Real)
  linarith
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem pow_mul_exp_quadratic_le_factorial_div_pow
    {r b a t : Real} (hr : 0 <= r) (hb : 0 < b)
    (hRate : a + b <= r) (ht : 1 <= t) (n : Nat) :
    t ^ n * Real.exp (-r * t ^ 2 + a * t) <=
      (Nat.factorial n : Real) / b ^ n := by
  have htNonneg : 0 <= t := by linarith
  have hSquare : t <= t ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ht htNonneg
    nlinarith
  have hR := mul_le_mul_of_nonneg_left hSquare hr
  have hAB := mul_le_mul_of_nonneg_right hRate htNonneg
  have hDecay : Real.exp (-r * t ^ 2 + a * t) <= Real.exp (-(b * t)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hTaylor := pow_mul_exp_neg_mul_le_factorial_div_pow hb htNonneg n
  exact (mul_le_mul_of_nonneg_left hDecay (show 0 <= t ^ n by positivity)).trans hTaylor
theorem sq_mul_exp_quadratic_le_thirty_two
    {a t : Real} (ha : a <= (1 / 2 : Real)) (ht : 1 <= t) :
    t ^ 2 * Real.exp (-(3 / 4 : Real) * t ^ 2 + a * t) <= 32 := by
  convert (pow_mul_exp_quadratic_le_factorial_div_pow
    (r := (3 / 4 : Real)) (b := (1 / 4 : Real)) (a := a) (t := t)
    (by norm_num) (by norm_num) (by linarith) ht 2) using 1
  norm_num
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem quarterPower_log_factorization
    {x t a : Real} (hx : 0 < x) (hSquare : t ^ 2 = Real.log x) :
    x ^ (1 / 4 : Real) * Real.log x =
      (x * Real.exp (-(a * t))) *
        (t ^ 2 * Real.exp (-(3 / 4 : Real) * t ^ 2 + a * t)) := by
  have hxExp : Real.exp (t ^ 2) = x := by rw [hSquare, Real.exp_log hx]
  have hSplit : Real.exp (t ^ 2 / 4) =
      Real.exp (t ^ 2) * Real.exp (-(a * t)) *
        Real.exp (-(3 / 4 : Real) * t ^ 2 + a * t) := by
    rw [<- Real.exp_add, <- Real.exp_add]
    congr 1
    ring
  have hArg : t ^ 2 * (1 / 4 : Real) = t ^ 2 / 4 := by ring
  rw [Real.rpow_def_of_pos hx, <- hSquare, hArg, hSplit, hxExp]
  ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem quarterPower_log_le_secondary_decay
    {x a : Real} (hx : 3 <= x) (ha : a <= (1 / 2 : Real)) :
    x ^ (1 / 4 : Real) * Real.log x <=
      32 * (x * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
  have hxPos : 0 < x := by linarith
  have hGeometry := sqrtLog_height_bounds hx
  have hBound := sq_mul_exp_quadratic_le_thirty_two ha hGeometry.1
  calc
    x ^ (1 / 4 : Real) * Real.log x =
        (x * Real.exp (-(a * Real.sqrt (Real.log x)))) *
          ((Real.sqrt (Real.log x)) ^ 2 *
            Real.exp (-(3 / 4 : Real) * (Real.sqrt (Real.log x)) ^ 2 +
              a * Real.sqrt (Real.log x))) :=
      quarterPower_log_factorization hxPos hGeometry.2.1
    _ <= (x * Real.exp (-(a * Real.sqrt (Real.log x)))) * 32 :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = 32 * (x * Real.exp (-(a * Real.sqrt (Real.log x)))) := by ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem div_exp_mul_sq_le_primary_decay
    {x t H a : Real} (hx : 0 <= x) (ht : 0 <= t)
    (hH : 0 <= H) (hUpper : H <= 2 * t ^ 2) (ha : a <= (1 / 2 : Real)) :
    x / Real.exp t * H ^ 2 <= 1536 * (x * Real.exp (-(a * t))) := by
  have hFourth : t ^ 4 * Real.exp (-t) <=
      384 * Real.exp (-((1 / 2 : Real) * t)) := by
    convert (pow_mul_exp_neg_le_factorial_div_pow_mul_exp
      (a := (1 / 2 : Real)) (b := (1 : Real))
      (by norm_num) (by norm_num) ht 4) using 1 <;> norm_num
  have hSquare : H ^ 2 <= 4 * t ^ 4 := by
    have hSq : 0 <= t ^ 2 := by positivity
    calc
      H ^ 2 <= (2 * t ^ 2) ^ 2 := sq_le_sq' (by linarith) hUpper
      _ = 4 * t ^ 4 := by ring
  have hDecay : Real.exp (-((1 / 2 : Real) * t)) <= Real.exp (-(a * t)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right ha ht
    linarith
  have hPolynomial : t ^ 4 * Real.exp (-t) <= 384 * Real.exp (-(a * t)) :=
    hFourth.trans (mul_le_mul_of_nonneg_left hDecay (by norm_num))
  calc
    x / Real.exp t * H ^ 2 <= x / Real.exp t * (4 * t ^ 4) :=
      mul_le_mul_of_nonneg_left hSquare (by positivity)
    _ = (4 * x) * (t ^ 4 * Real.exp (-t)) := by
      rw [Real.exp_neg]
      field_simp
    _ <= (4 * x) * (384 * Real.exp (-(a * t))) :=
      mul_le_mul_of_nonneg_left hPolynomial (by positivity)
    _ = 1536 * (x * Real.exp (-(a * t))) := by ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem primaryRemainder_selectedHeight_le_exp
    {a : Real} (ha : a <= (1 / 2 : Real)) {N x : Nat}
    (hN : 3 <= N) (hx : 3 <= x)
    (hModulus : (N : Real) <= Real.exp (Real.sqrt (Real.log x))) :
    (x : Real) / Real.exp (Real.sqrt (Real.log x)) *
      Real.log ((N * x : Nat) : Real) ^ 2 <=
        1536 * ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
  let t : Real := Real.sqrt (Real.log x)
  let H : Real := Real.log ((N * x : Nat) : Real)
  have hxReal : (3 : Real) <= (x : Real) := Nat.cast_le.mpr hx
  have hNReal : (3 : Real) <= (N : Real) := Nat.cast_le.mpr hN
  have hxPos : 0 < (x : Real) := by linarith
  have hNPos : 0 < (N : Real) := by linarith
  have hGeometry := BombieriVinogradov.RealAnalysis.sqrtLog_height_bounds hxReal
  have htOne : 1 <= t := hGeometry.1
  have htNonneg : 0 <= t := by linarith
  have hSquare : t ^ 2 = Real.log x := hGeometry.2.1
  have htLeSquare : t <= t ^ 2 := by
    have h := mul_le_mul_of_nonneg_left htOne htNonneg
    nlinarith
  have hProduct : H = Real.log N + Real.log x := by
    dsimp [H]
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hNPos) (ne_of_gt hxPos)]
  have hModulusLog : Real.log N <= t := by
    have h := Real.log_le_log hNPos hModulus
    simpa only [Real.log_exp, t] using h
  have hLogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hLogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hH : 0 <= H := by
    rw [hProduct]
    linarith
  have hUpper : H <= 2 * t ^ 2 := by
    rw [hProduct]
    linarith
  have hBound := BombieriVinogradov.RealAnalysis.div_exp_mul_sq_le_primary_decay
    (Nat.cast_nonneg x) htNonneg hH hUpper ha
  simpa only [t, H] using hBound
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.RealAnalysis
theorem exponentialLog_scale_cancellation
    {x t a : Real} (hx : 0 < x) (hSquare : t ^ 2 = Real.log x) :
    (x * Real.exp (-(a * t))) * Real.exp (-t ^ 2 + a * t) = 1 := by
  have hxExp : x = Real.exp (t ^ 2) := by rw [hSquare, Real.exp_log hx]
  have hCancel : t ^ 2 + (-(a * t)) + (-t ^ 2 + a * t) = 0 := by ring
  rw [hxExp, <- Real.exp_add, <- Real.exp_add, hCancel, Real.exp_zero]
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem pow_le_exponentialLog_scale
    {x t a b : Real} (hx : 0 < x) (hSquare : t ^ 2 = Real.log x)
    (ht : 1 <= t) (hb : 0 < b) (hRate : a + b <= 1) (n : Nat) :
    t ^ n <= ((Nat.factorial n : Real) / b ^ n) *
      (x * Real.exp (-(a * t))) := by
  have hQuadratic : t ^ n * Real.exp (-t ^ 2 + a * t) <=
      (Nat.factorial n : Real) / b ^ n := by
    simpa using (pow_mul_exp_quadratic_le_factorial_div_pow
      (r := (1 : Real)) (by norm_num) hb hRate ht n)
  have hCancel := exponentialLog_scale_cancellation (a := a) hx hSquare
  calc
    t ^ n = t ^ n * 1 := by ring
    _ = t ^ n * ((x * Real.exp (-(a * t))) *
        Real.exp (-t ^ 2 + a * t)) := by rw [hCancel]
    _ = (x * Real.exp (-(a * t))) *
        (t ^ n * Real.exp (-t ^ 2 + a * t)) := by ring
    _ <= (x * Real.exp (-(a * t))) *
        ((Nat.factorial n : Real) / b ^ n) :=
      mul_le_mul_of_nonneg_left hQuadratic (by positivity)
    _ = ((Nat.factorial n : Real) / b ^ n) *
        (x * Real.exp (-(a * t))) := by ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem logarithmicEulerMass_le_exp
    {a : Real} (ha : a <= (1 / 2 : Real)) {N x : Nat}
    (hN : 3 <= N) (hx : 3 <= x)
    (hMod : (N : Real) <= Real.exp (Real.sqrt (Real.log x))) :
    Real.log N * Real.log x / Real.log (2 : Real) <=
      (48 / Real.log (2 : Real)) *
        ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
  have hxReal : (3 : Real) <= (x : Real) := Nat.cast_le.mpr hx
  have hNReal : (3 : Real) <= (N : Real) := Nat.cast_le.mpr hN
  have hxPos : (0 : Real) < (x : Real) := by linarith
  have hNPos : (0 : Real) < (N : Real) := by linarith
  let t : Real := Real.sqrt (Real.log x)
  have htOne : 1 <= t := (sqrtLog_height_bounds hxReal).1
  have hSquare : t ^ 2 = Real.log x := (sqrtLog_height_bounds hxReal).2.1
  have hModulusLog : Real.log N <= t := by
    have hLog := Real.log_le_log hNPos hMod
    simpa only [Real.log_exp, t] using hLog
  have hLogNonneg : 0 <= Real.log x := Real.log_nonneg (by linarith)
  have hMass : Real.log N * Real.log x <= t ^ 3 := by
    calc
      Real.log N * Real.log x <= t * Real.log x :=
        mul_le_mul_of_nonneg_right hModulusLog hLogNonneg
      _ = t * t ^ 2 := congrArg (fun r : Real => t * r) hSquare.symm
      _ = t ^ 3 := by ring
  have hCube : t ^ 3 <= 48 * ((x : Real) * Real.exp (-(a * t))) := by
    convert (pow_le_exponentialLog_scale (a := a) (b := (1 / 2 : Real))
      hxPos hSquare htOne (by norm_num) (by linarith) 3) using 1
    norm_num
  have hLogTwo : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  calc
    Real.log N * Real.log x / Real.log (2 : Real) <=
        (48 * ((x : Real) * Real.exp (-(a * t)))) / Real.log (2 : Real) :=
      div_le_div_of_nonneg_right (hMass.trans hCube) hLogTwo.le
    _ = (48 / Real.log (2 : Real)) *
        ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
      dsimp [t]
      ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_characterChebyshevSum_sub_primitive_le_exp
    {a : Real} (ha : a <= (1 / 2 : Real)) {N x : Nat} [NeZero N]
    (hN : 3 <= N) (chi : _root_.DirichletCharacter Complex N)
    (hx : 3 <= x)
    (hMod : (N : Real) <= Real.exp (Real.sqrt (Real.log x))) :
    norm (characterChebyshevSum x chi -
      characterChebyshevSum x chi.primitiveCharacter) <=
        (48 / Real.log (2 : Real)) *
          ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
  have hxPos : 0 < x := Nat.lt_of_lt_of_le (by decide : 0 < 3) hx
  exact (norm_characterChebyshevSum_sub_primitive_le (NeZero.ne N) chi hxPos).trans
    (BombieriVinogradov.RealAnalysis.logarithmicEulerMass_le_exp ha hN hx hMod)
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.RealAnalysis
theorem cubic_sub_quartic_le
    {a k u : Real} (ha : 0 <= a) (hk : 0 < k) (hu : 0 <= u) :
    a * u ^ 3 - k * u ^ 4 <= a ^ 4 / k ^ 3 := by
  have hRightNonneg : 0 <= a ^ 4 / k ^ 3 := by positivity
  by_cases hCut : u <= a / k
  case pos =>
    have hCube : u ^ 3 <= (a / k) ^ 3 := by gcongr
    have hMain : a * u ^ 3 <= a * (a / k) ^ 3 :=
      mul_le_mul_of_nonneg_left hCube ha
    have hFourth : 0 <= k * u ^ 4 := by positivity
    calc
      a * u ^ 3 - k * u ^ 4 <= a * u ^ 3 := sub_le_self _ hFourth
      _ <= a * (a / k) ^ 3 := hMain
      _ = a ^ 4 / k ^ 3 := by ring
  case neg =>
    have hCutLt : a / k < u := lt_of_not_ge hCut
    have hScaled := mul_le_mul_of_nonneg_left hCutLt.le hk.le
    have hCancel : k * (a / k) = a := by field_simp
    rw [hCancel] at hScaled
    have hDifference : a - k * u <= 0 := by linarith
    have hProduct : (a - k * u) * u ^ 3 <= 0 :=
      mul_nonpos_of_nonpos_of_nonneg hDifference (by positivity)
    calc
      a * u ^ 3 - k * u ^ 4 = (a - k * u) * u ^ 3 := by ring
      _ <= 0 := hProduct
      _ <= a ^ 4 / k ^ 3 := hRightNonneg
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem exp_neg_quartic_le_exp_cubic
    {a k u : Real} (ha : 0 <= a) (hk : 0 < k) (hu : 0 <= u) :
    Real.exp (-(k * u ^ 4)) <=
      Real.exp (a ^ 4 / k ^ 3) * Real.exp (-(a * u ^ 3)) := by
  have hBalance := cubic_sub_quartic_le ha hk hu
  have hExponent : -(k * u ^ 4) <= a ^ 4 / k ^ 3 + (-(a * u ^ 3)) := by
    linarith
  calc
    Real.exp (-(k * u ^ 4)) <= Real.exp (a ^ 4 / k ^ 3 + (-(a * u ^ 3))) :=
      Real.exp_le_exp.mpr hExponent
    _ = Real.exp (a ^ 4 / k ^ 3) * Real.exp (-(a * u ^ 3)) := Real.exp_add _ _
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sixthRoot_cube_eq_sqrt {L : Real} (hL : 0 <= L) :
    (L ^ (1 / 6 : Real)) ^ (3 : Nat) = Real.sqrt L := by
  calc
    (L ^ (1 / 6 : Real)) ^ (3 : Nat) =
        (L ^ (1 / 6 : Real)) ^ (3 : Real) := (Real.rpow_natCast _ 3).symm
    _ = L ^ ((1 / 6 : Real) * 3) := (Real.rpow_mul hL (1 / 6) 3).symm
    _ = L ^ (1 / 2 : Real) := by norm_num
    _ = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
theorem sixthRoot_fourth_eq_twoThirds {L : Real} (hL : 0 <= L) :
    (L ^ (1 / 6 : Real)) ^ (4 : Nat) = L ^ (2 / 3 : Real) := by
  calc
    (L ^ (1 / 6 : Real)) ^ (4 : Nat) =
        (L ^ (1 / 6 : Real)) ^ (4 : Real) := (Real.rpow_natCast _ 4).symm
    _ = L ^ ((1 / 6 : Real) * 4) := (Real.rpow_mul hL (1 / 6) 4).symm
    _ = L ^ (2 / 3 : Real) := by norm_num
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem exp_neg_twoThirds_le_exp_sqrt
    {a k L : Real} (ha : 0 <= a) (hk : 0 < k) (hL : 0 <= L) :
    Real.exp (-(k * L ^ (2 / 3 : Real))) <=
      Real.exp (a ^ 4 / k ^ 3) * Real.exp (-(a * Real.sqrt L)) := by
  have h := exp_neg_quartic_le_exp_cubic ha hk (Real.rpow_nonneg hL (1 / 6))
  simpa only [sixthRoot_fourth_eq_twoThirds hL, sixthRoot_cube_eq_sqrt hL] using h
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem rpow_neg_siegelExponent_of_rpow
    {L A : Real} (hL : 0 < L) (hA : 0 < A) :
    (L ^ A) ^ (-(1 / (3 * A))) = L ^ (-(1 / 3 : Real)) := by
  have hExponent : A * (-(1 / (3 * A))) = -(1 / 3 : Real) := by field_simp
  calc
    (L ^ A) ^ (-(1 / (3 * A))) = L ^ (A * (-(1 / (3 * A)))) :=
      (Real.rpow_mul hL.le A (-(1 / (3 * A)))).symm
    _ = L ^ (-(1 / 3 : Real)) := congrArg (fun r : Real => L ^ r) hExponent
theorem rpow_neg_third_mul_self {L : Real} (hL : 0 < L) :
    L ^ (-(1 / 3 : Real)) * L = L ^ (2 / 3 : Real) := by
  calc
    L ^ (-(1 / 3 : Real)) * L = L ^ (-(1 / 3 : Real)) * L ^ (1 : Real) :=
      congrArg (fun r : Real => L ^ (-(1 / 3 : Real)) * r) (Real.rpow_one L).symm
    _ = L ^ (-(1 / 3 : Real) + 1) := (Real.rpow_add hL (-(1 / 3)) 1).symm
    _ = L ^ (2 / 3 : Real) := by norm_num
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem twoThirds_le_neg_siegelExponent_mul
    {A L N : Real} (hA : 0 < A) (hL : 0 < L) (hN : 0 < N)
    (hMod : N <= L ^ A) :
    L ^ (2 / 3 : Real) <= N ^ (-(1 / (3 * A))) * L := by
  have hExponentPos : 0 < 1 / (3 * A) := by positivity
  have hExponentNeg : -(1 / (3 * A)) <= 0 := by linarith
  have hPower := Real.rpow_le_rpow_of_nonpos hN hMod hExponentNeg
  rw [rpow_neg_siegelExponent_of_rpow hL hA] at hPower
  calc
    L ^ (2 / 3 : Real) = L ^ (-(1 / 3 : Real)) * L :=
      (rpow_neg_third_mul_self hL).symm
    _ <= N ^ (-(1 / (3 * A))) * L := mul_le_mul_of_nonneg_right hPower hL.le
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem exp_neg_siegelPower_mul_le_exp_sqrt
    {a A k L N : Real} (ha : 0 <= a) (hA : 0 < A) (hk : 0 < k)
    (hL : 0 < L) (hN : 0 < N) (hMod : N <= L ^ A) :
    Real.exp (-(k * N ^ (-(1 / (3 * A)))) * L) <=
      Real.exp (a ^ 4 / k ^ 3) * Real.exp (-(a * Real.sqrt L)) := by
  have hPower := twoThirds_le_neg_siegelExponent_mul hA hL hN hMod
  have hScaled := mul_le_mul_of_nonneg_left hPower hk.le
  have hExponent : -(k * N ^ (-(1 / (3 * A)))) * L <=
      -(k * L ^ (2 / 3 : Real)) := by
    calc
      -(k * N ^ (-(1 / (3 * A)))) * L =
          -(k * (N ^ (-(1 / (3 * A))) * L)) := by ring
      _ <= -(k * L ^ (2 / 3 : Real)) := neg_le_neg hScaled
  exact (Real.exp_le_exp.mpr hExponent).trans
    (exp_neg_twoThirds_le_exp_sqrt ha hk hL.le)
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_exceptionalPower_le_polylog_decay
    {a A k : Real} (ha : 0 <= a) (hA : 0 < A) (hk : 0 < k)
    {N x : Nat} (hN : (0 : Real) < (N : Real)) (hx : 2 <= x)
    (hMod : (N : Real) <= (Real.log x) ^ A) {beta : Complex}
    (hLower : (3 / 4 : Real) <= beta.re)
    (hGap : k * (N : Real) ^ (-(1 / (3 * A))) <= 1 - beta.re) :
    norm (exceptionalZeroContribution x (some beta)) <=
      ((4 / 3 : Real) * Real.exp (a ^ 4 / k ^ 3)) *
        ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
  have hxReal : (2 : Real) <= (x : Real) := Nat.cast_le.mpr hx
  have hxOne : (1 : Real) <= (x : Real) := by linarith
  have hxNonneg : (0 : Real) <= (x : Real) := by linarith
  have hLog : 0 < Real.log x := Real.log_pos (by linarith)
  have hRe : beta.re <= 1 - k * (N : Real) ^ (-(1 / (3 * A))) := by linarith
  have hReciprocal := norm_one_div_le_four_thirds_of_three_quarters_le_re hLower
  have hPower : norm (exceptionalZeroContribution x (some beta)) <=
      ((x : Real) * Real.exp (-(k * (N : Real) ^ (-(1 / (3 * A)))) * Real.log x)) *
        norm ((1 : Complex) / beta) := by
    have h := BombieriVinogradov.ComplexAnalysis.norm_real_cpow_div_le_exp_gap_mul_reciprocal
      hxOne hRe
    simpa only [exceptionalZeroContribution, Complex.ofReal_natCast] using h
  have hDecay := BombieriVinogradov.RealAnalysis.exp_neg_siegelPower_mul_le_exp_sqrt
    ha hA hk hLog hN hMod
  calc
    norm (exceptionalZeroContribution x (some beta)) <=
        ((x : Real) * Real.exp (-(k * (N : Real) ^ (-(1 / (3 * A)))) * Real.log x)) *
          norm ((1 : Complex) / beta) := hPower
    _ <= ((x : Real) * Real.exp (-(k * (N : Real) ^ (-(1 / (3 * A)))) * Real.log x)) *
        (4 / 3) := mul_le_mul_of_nonneg_left hReciprocal (by positivity)
    _ <= ((x : Real) * (Real.exp (a ^ 4 / k ^ 3) *
        Real.exp (-(a * Real.sqrt (Real.log x))))) * (4 / 3) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDecay hxNonneg) (by norm_num)
    _ = ((4 / 3 : Real) * Real.exp (a ^ 4 / k ^ 3)) *
        ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) := by ring
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.RealAnalysis
theorem log_le_two_mul_sqrt {t : Real} (ht : 0 < t) :
    Real.log t <= 2 * Real.sqrt t := by
  have hRoot : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hBound := Real.log_le_sub_one_of_pos hRoot
  have hLogRoot := Real.log_sqrt ht.le
  linarith
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem two_mul_mul_log_le_of_large
    {A t : Real} (hA : 0 <= A) (ht : 1 <= t) (hThreshold : 16 * A ^ 2 <= t) :
    (2 * A) * Real.log t <= t := by
  have htPos : 0 < t := by linarith
  have hSquare : (4 * A) ^ 2 <= t := by nlinarith only [hThreshold]
  have hFourA : 4 * A <= Real.sqrt t :=
    (Real.le_sqrt (by positivity) htPos.le).mpr hSquare
  have hLog := log_le_two_mul_sqrt htPos
  calc
    (2 * A) * Real.log t <= (2 * A) * (2 * Real.sqrt t) :=
      mul_le_mul_of_nonneg_left hLog (by positivity)
    _ = (4 * A) * Real.sqrt t := by ring
    _ <= Real.sqrt t * Real.sqrt t :=
      mul_le_mul_of_nonneg_right hFourA (Real.sqrt_nonneg t)
    _ = t := Real.mul_self_sqrt htPos.le
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sq_rpow_le_exp_of_large
    {A t : Real} (hA : 0 <= A) (ht : 1 <= t) (hThreshold : 16 * A ^ 2 <= t) :
    (t ^ 2) ^ A <= Real.exp t := by
  have htPos : 0 < t := by linarith
  have hSquarePos : 0 < t ^ 2 := by positivity
  have hLogSquare : Real.log (t ^ 2) = 2 * Real.log t := Real.log_pow t 2
  have hLogProduct : Real.log (t ^ 2) * A = (2 * A) * Real.log t := by
    rw [hLogSquare]
    ring
  calc
    (t ^ 2) ^ A = Real.exp (Real.log (t ^ 2) * A) :=
      Real.rpow_def_of_pos hSquarePos A
    _ = Real.exp ((2 * A) * Real.log t) := congrArg Real.exp hLogProduct
    _ <= Real.exp t := Real.exp_le_exp.mpr (two_mul_mul_log_le_of_large hA ht hThreshold)
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem modulus_le_exp_sqrtLog_of_large
    {A : Real} (hA : 0 <= A) {N x : Nat} (hx : 3 <= x)
    (hMod : (N : Real) <= (Real.log x) ^ A)
    (hThreshold : 16 * A ^ 2 <= Real.sqrt (Real.log x)) :
    (N : Real) <= Real.exp (Real.sqrt (Real.log x)) := by
  have hxReal : (3 : Real) <= (x : Real) := Nat.cast_le.mpr hx
  have hGeometry := BombieriVinogradov.RealAnalysis.sqrtLog_height_bounds hxReal
  have hCutoff := BombieriVinogradov.RealAnalysis.sq_rpow_le_exp_of_large
    hA hGeometry.1 hThreshold
  have hPower : (Real.log x) ^ A <= Real.exp (Real.sqrt (Real.log x)) := by
    simpa only [hGeometry.2.1] using hCutoff
  exact hMod.trans hPower
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.VaughanMeanValue
theorem norm_psiCharacterSum_le_mul_log
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (x : Nat) :
    norm (psiCharacterSum x N chi) <= (x : Real) * Real.log x := by
  unfold psiCharacterSum
  calc
    norm (Finset.sum (Finset.Icc 1 x) (fun n =>
        (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N))) <=
        Finset.sum (Finset.Icc 1 x) (fun _ => Real.log x) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro n hn
      have hBounds := Finset.mem_Icc.mp hn
      have hnPos : (0 : Real) < (n : Real) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hBounds.1)
      have hnLe : (n : Real) <= (x : Real) := Nat.cast_le.mpr hBounds.2
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (chi.norm_le_one n)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnPos hnLe))
    _ = (x : Real) * Real.log x := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
end BombieriVinogradov.VaughanMeanValue
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sq_le_exp_window {a t T : Real}
    (ha : 0 <= a) (ht : 0 <= t) (h : t <= T) :
    t ^ 2 <= (T ^ 2 * Real.exp (a * T)) * Real.exp (-(a * t)) := by
  have hExp : 1 <= Real.exp (a * T) * Real.exp (-(a * t)) := by
    rw [<- Real.exp_add, <- Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    t ^ 2 <= T ^ 2 := by gcongr
    _ = T ^ 2 * 1 := by ring
    _ <= T ^ 2 * (Real.exp (a * T) * Real.exp (-(a * t))) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = (T ^ 2 * Real.exp (a * T)) * Real.exp (-(a * t)) := by ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_characterChebyshevSum_le_boundedHeight
    {a T : Real} (ha : 0 <= a) {N x : Nat}
    (chi : _root_.DirichletCharacter Complex N) (hx : 2 <= x)
    (hHeight : Real.sqrt (Real.log x) <= T) :
    norm (characterChebyshevSum x chi) <=
      (T ^ 2 * Real.exp (a * T)) *
        ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
  have hxReal : (2 : Real) <= (x : Real) := Nat.cast_le.mpr hx
  have hxOne : (1 : Real) <= (x : Real) := by linarith
  have hLog : 0 <= Real.log (x : Real) := Real.log_nonneg hxOne
  have hWindow := BombieriVinogradov.RealAnalysis.sq_le_exp_window ha
    (Real.sqrt_nonneg (Real.log x)) hHeight
  rw [Real.sq_sqrt hLog] at hWindow
  have hPsi : norm (characterChebyshevSum x chi) <= (x : Real) * Real.log x :=
    BombieriVinogradov.VaughanMeanValue.norm_psiCharacterSum_le_mul_log chi x
  calc
    norm (characterChebyshevSum x chi) <= (x : Real) * Real.log x := hPsi
    _ <= (x : Real) * ((T ^ 2 * Real.exp (a * T)) *
        Real.exp (-(a * Real.sqrt (Real.log x)))) :=
      mul_le_mul_of_nonneg_left hWindow (by positivity)
    _ = (T ^ 2 * Real.exp (a * T)) *
        ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) := by ring
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem sqrtLog_height_split (A : Real) {x : Nat} (hx : 2 <= x) :
    Or (And (3 <= x) (16 * A ^ 2 <= Real.sqrt (Real.log x)))
      (Real.sqrt (Real.log x) <= 1 + 16 * A ^ 2) := by
  by_cases hxThree : 3 <= x
  case pos =>
    by_cases hLarge : 16 * A ^ 2 <= Real.sqrt (Real.log x)
    case pos => exact Or.inl (And.intro hxThree hLarge)
    case neg =>
      apply Or.inr
      nlinarith
  case neg =>
    have hxTwo : x = 2 :=
      Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hxThree)) hx
    subst x
    have hLog : Real.log (2 : Real) <= 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
      linarith
    have hSqrt : Real.sqrt (Real.log (2 : Real)) <= 1 := Real.sqrt_le_one.mpr hLog
    apply Or.inr
    change Real.sqrt (Real.log (2 : Real)) <= 1 + 16 * A ^ 2
    have hSquare : 0 <= A ^ 2 := by positivity
    nlinarith
end BombieriVinogradov.SiegelWalfisz
end

open Finset Real BombieriVinogradov.SiegelWalfisz
open scoped BigOperators

theorem OMA.h2DistributionPrimitiveTransfer :
  (
    let ψ {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) :=
      ∑ n ∈ Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n:ZMod q)
    ∃ a > (0:ℝ), a≤1/2 ∧ ∀ A : ℝ, 0<A → ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q]
      (χ : DirichletCharacter ℂ q), χ≠1 → χ.IsPrimitive → ∀ {x : ℕ}, 3≤x → (q:ℝ)≤(log x)^A →
        ‖ψ χ x‖ ≤ C*((x:ℝ)*exp (-(a*sqrt (log x))))
  ) → (
    let ψ {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) :=
      ∑ n ∈ Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n:ZMod q)
    ∃ a > (0:ℝ), ∀ A : ℝ, 0<A → ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q]
      (χ : DirichletCharacter ℂ q), χ≠1 → ∀ {x : ℕ}, 2≤x → (q:ℝ)≤(log x)^A →
        ‖ψ χ x‖ ≤ C*((x:ℝ)*exp (-(a*sqrt (log x))))
  ) := by
  intro hPrimitive
  obtain ⟨a, ha, hHalf, hPrimitive⟩ := hPrimitive
  refine ⟨a, ha, ?_⟩
  intro A hA
  obtain ⟨C, hC, hBound⟩ := hPrimitive A hA
  let K : ℝ := 48 / log 2
  let T : ℝ := 1 + 16 * A ^ 2
  let B : ℝ := T ^ 2 * exp (a * T)
  have hK : 0 ≤ K := div_nonneg (by norm_num) (log_nonneg (by norm_num))
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (exp_nonneg _)
  refine ⟨C + K + B, by linarith, ?_⟩
  intro q inst χ hχ x hx hMod
  let scale : ℝ := (x : ℝ) * exp (-(a * sqrt (log x)))
  have hScale : 0 ≤ scale := mul_nonneg (Nat.cast_nonneg _) (exp_nonneg _)
  change ‖characterChebyshevSum x χ‖ ≤ (C + K + B) * scale
  rcases sqrtLog_height_split A hx with ⟨hx3, hLarge⟩ | hSmall
  · letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hq := BombieriVinogradov.DirichletCharacter.three_le_level_of_ne_one χ hχ
    have hχp := BombieriVinogradov.DirichletCharacter.primitiveCharacter_ne_one_of_ne_one χ hχ
    have hqBound : (χ.conductor : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr
      (BombieriVinogradov.DirichletCharacter.conductor_le_level χ)
    have hLift : ‖characterChebyshevSum x χ.primitiveCharacter‖ ≤ C * scale :=
      hBound χ.primitiveCharacter hχp χ.primitiveCharacter_isPrimitive hx3
        (hqBound.trans hMod)
    have hCorrection : ‖characterChebyshevSum x χ -
        characterChebyshevSum x χ.primitiveCharacter‖ ≤ K * scale :=
      norm_characterChebyshevSum_sub_primitive_le_exp hHalf hq χ hx3
        (modulus_le_exp_sqrtLog_of_large hA.le hx3 hMod hLarge)
    calc
      ‖characterChebyshevSum x χ‖ = ‖(characterChebyshevSum x χ -
          characterChebyshevSum x χ.primitiveCharacter) +
          characterChebyshevSum x χ.primitiveCharacter‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ K * scale + C * scale := add_le_add hCorrection hLift
      _ ≤ (C + K + B) * scale := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) hScale
  · have hBounded : ‖characterChebyshevSum x χ‖ ≤ B * scale :=
      norm_characterChebyshevSum_le_boundedHeight ha.le χ hx hSmall
    exact hBounded.trans (mul_le_mul_of_nonneg_right (by linarith) hScale)

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

private theorem normMultisetSumLe (S : Multiset ℂ) (f : ℂ → ℂ) (g : ℂ → ℝ)
    (h : ∀ z ∈ S, ‖f z‖ ≤ g z) : ‖(S.map f).sum‖ ≤ (S.map g).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h z (by simp))
      (ih fun w hw => h w (by simp [hw])))

private theorem sumMultisetScale (S : Multiset ℂ) (r : ℝ) (f : ℂ → ℝ) :
    (S.map (fun z => r * f z)).sum = r * (S.map f).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add]

private theorem treatZeros (hSiegel :
    ∀ e > (0:ℝ), ∃ c > 0,
      ∀ q [NeZero q] (χ : DirichletCharacter ℂ q), χ^2=1 → χ≠1 →
        ∀ t : ℝ, 1-c*(q:ℝ)^(-e)<t → χ.LFunction t≠0)
    (hData :
    let ψ {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) :=
      ∑ n ∈ Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n:ZMod q)
    let K (x : ℕ) (z : ℂ) := ((x:ℂ)^z-1)/z
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ≠1 → χ.IsPrimitive → ∀ {x : ℕ}, 3≤x →
      let t := exp (sqrt (log x))
      (q:ℝ)≤t → ∃ (S : Multiset ℂ) (e : Option ℂ),
      (∀ z ∈ S, c/(log q+log (t+2))≤1-z.re) ∧
      (S.map (fun z => ‖(1:ℂ)/z‖)).sum≤C*(log q+log ((⌈t⌉₊:ℝ)+2))^2 ∧
      (match e with
       | none => True
       | some b => χ^2=1 ∧ χ.LFunction b=0 ∧ b.im=0 ∧ 3/4≤b.re ∧ b.re<1) ∧
      let W := match e with | none => 0 | some b => -K x b-K x (1-b)
      ‖ψ χ x+(S.map (K x)).sum-W‖≤C*((x:ℝ)/t*(log ((q*x:ℕ):ℝ))^2)) :
    let ψ {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) :=
      ∑ n ∈ Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n:ZMod q)
    ∃ a > (0:ℝ), a≤1/2 ∧ ∀ A : ℝ, 0<A → ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q]
      (χ : DirichletCharacter ℂ q), χ≠1 → χ.IsPrimitive → ∀ {x : ℕ}, 3≤x → (q:ℝ)≤(log x)^A →
        ‖ψ χ x‖ ≤ C*((x:ℝ)*exp (-(a*sqrt (log x)))) := by
  dsimp only at hData ⊢
  obtain ⟨c,hc,C,hC,hData⟩ := hData
  obtain ⟨a,ha,haHalf,hRate⟩ := BombieriVinogradov.RealAnalysis.exists_positive_small_decay_rate hc
  refine ⟨a,ha,haHalf,?_⟩
  intro A hA
  have heps : 0 < 1/(3*A) := by positivity
  obtain ⟨k,hk,hGap⟩ := hSiegel (1/(3*A)) heps
  let Kexc : ℝ := (4/3)*exp (a^4/k^3)
  let Kzero : ℝ := 32*C/a^2 + 32*C
  let Kremainder : ℝ := 1536*C
  let Ktotal : ℝ := Kremainder+Kzero+Kexc+4/3+32
  let Ksmall : ℝ := (1+16*A^2)^2 * exp (a*(1+16*A^2))
  have hKexc : 0 < Kexc := by dsimp [Kexc]; positivity
  have hKzero : 0 ≤ Kzero := by dsimp [Kzero]; positivity
  have hKremainder : 0 ≤ Kremainder := by dsimp [Kremainder]; positivity
  have hKsmall : 0 ≤ Ksmall := by dsimp [Ksmall]; positivity
  have hKtotal : 0 < Ktotal := by dsimp [Ktotal]; linarith
  refine ⟨Ktotal+Ksmall,by linarith,?_⟩
  intro q inst χ hχ hPrim x hx hqLog
  let F : ℝ := (x:ℝ) * exp (-(a*sqrt (log x)))
  let ψ : ℂ := ∑ n∈Icc 1 x, (ArithmeticFunction.vonMangoldt n:ℂ)*χ (n:ZMod q)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  change ‖ψ‖ ≤ (Ktotal+Ksmall)*F
  rcases sqrtLog_height_split A (show 2≤x by omega) with ⟨_,hLarge⟩ | hSmall
  · let s := sqrt (log (x:ℝ))
    let t := exp s
    let H := log q + log ((⌈t⌉₊:ℝ)+2)
    let δ := c/(log q + log (t+2))
    let M := (x:ℝ)*exp (-δ*log x)
    let P := (x:ℝ)/t*(log ((q*x:ℕ):ℝ))^2
    let K (z : ℂ) := ((x:ℂ)^z-1)/z
    have hxReal : (3:ℝ) ≤ x := by exact_mod_cast hx
    have hxOne : (1:ℝ) ≤ x := by linarith
    have hxPos : (0:ℝ) < x := by linarith
    have hq := BombieriVinogradov.DirichletCharacter.three_le_level_of_ne_one χ hχ
    have hqPos : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
    have hMod : (q:ℝ) ≤ t := modulus_le_exp_sqrtLog_of_large hA.le hx hqLog hLarge
    have ⟨hsRoot,hsSquare,_,_⟩ := BombieriVinogradov.RealAnalysis.sqrtLog_height_bounds hxReal
    change 1 ≤ s at hsRoot
    change s^2=log (x:ℝ) at hsSquare
    have hLogOne : 1≤log (x:ℝ) := by nlinarith
    have hSlope : a*s ≤ log (x:ℝ)/2 := by
      have hRateHalf := mul_le_mul_of_nonneg_right haHalf (show 0 ≤ s by linarith)
      have hRootSq := mul_nonneg (show 0 ≤ s-1 by linarith) (show 0 ≤ s by linarith)
      nlinarith only [hRateHalf, hRootSq, hsSquare]
    have hExp : exp (log (x:ℝ)-a*s) = F := by
      simp only [F,s,Real.exp_sub,Real.exp_log hxPos,div_eq_mul_inv,← Real.exp_neg]
    have hFone : 1≤F := by rw [←hExp]; exact Real.one_le_exp (by linarith)
    have hLogF : log (x:ℝ) ≤ 2*F := by
      have hLower : log (x:ℝ)/2 ≤ exp (log (x:ℝ)/2) := by
        linarith [Real.add_one_le_exp (log (x:ℝ)/2)]
      have h := hLower.trans
        (Real.exp_le_exp.mpr (show log (x:ℝ)/2 ≤ log (x:ℝ)-a*s by linarith))
      rw [hExp] at h
      linarith
    obtain ⟨S,e,hZero,hRecip,hException,hFormula⟩ := hData χ hχ hPrim hx hMod
    let W : ℂ := match e with | none => 0 | some b => -K b-K (1-b)
    have hFormula' : ‖ψ+(S.map K).sum-W‖ ≤ C*P := by
      cases e <;> simpa only [ψ, K, W, P, t, s] using hFormula
    have hP : P ≤ 1536*F := primaryRemainder_selectedHeight_le_exp haHalf hq hx hMod
    have hFormulaF : ‖ψ+(S.map K).sum-W‖ ≤ Kremainder*F := by
      calc
        _ ≤ C*P := hFormula'
        _ ≤ C*(1536*F) := mul_le_mul_of_nonneg_left hP hC.le
        _ = _ := by dsimp [Kremainder]; ring
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hCentered (z : ℂ) (hz : z ∈ S) : ‖K z‖ ≤ (M+1)*‖(1:ℂ)/z‖ := by
      have h := BombieriVinogradov.ComplexAnalysis.norm_real_cpow_div_le_exp_gap_mul_reciprocal
        hxOne (show z.re≤1-δ by have hh := hZero z hz; change δ≤1-z.re at hh; linarith)
      dsimp [K]
      rw [sub_div, add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (by
        simpa only [Complex.ofReal_natCast] using h) le_rfl)
    have hRegular : C*M*H^2 ≤ (32*C/a^2)*F :=
      selectedZeroSumScale_le_exp hC.le hc ha hRate hq hx hMod
    have hH : H≤4*s := (sqrtLogHeight_log_scales hq hx hMod).2
    have hH0 : 0≤H := by
      have hn : 0 ≤ (⌈t⌉₊:ℝ) := Nat.cast_nonneg _
      have hh : 0 ≤ log ((⌈t⌉₊:ℝ)+2) := log_nonneg (by linarith)
      exact add_nonneg (log_natCast_nonneg q) hh
    have hH2 : H^2 ≤ 16*log (x:ℝ) := by
      calc
        _ ≤ (4*s)^2 := pow_le_pow_left₀ hH0 hH 2
        _ = _ := by rw [← hsSquare]; ring
    have hSum : ‖(S.map K).sum‖ ≤ Kzero*F := by
      calc
        _ ≤ (S.map (fun z => (M+1)*‖(1:ℂ)/z‖)).sum := normMultisetSumLe S _ _ hCentered
        _ = (M+1)*(S.map (fun z => ‖(1:ℂ)/z‖)).sum := sumMultisetScale S _ _
        _ ≤ (M+1)*(C*H^2) := mul_le_mul_of_nonneg_left hRecip (by linarith)
        _ = C*M*H^2+C*H^2 := by ring
        _ ≤ (32*C/a^2)*F+C*(16*(2*F)) := add_le_add hRegular
          (mul_le_mul_of_nonneg_left (hH2.trans (mul_le_mul_of_nonneg_left hLogF (by norm_num))) hC.le)
        _ = _ := by dsimp [Kzero]; ring
    have hW : ‖W‖ ≤ (Kexc+4/3+32)*F := by
      cases e with
      | none =>
        change ‖(0:ℂ)‖ ≤ _
        rw [norm_zero]
        exact mul_nonneg (by linarith) hF
      | some b =>
        obtain ⟨hSquare,hIsZero,hIm,hLower,hUpper⟩ := hException
        have hReal : (b.re:ℂ) = b := by apply Complex.ext <;> simp [hIm]
        have hRealGap : k*(q:ℝ)^(-(1/(3*A))) ≤ 1-b.re := by
          by_contra! hn
          have hNonzero := hGap q χ hSquare hχ b.re (by linarith)
          apply hNonzero
          rwa [hReal]
        have hPower := norm_exceptionalPower_le_polylog_decay ha.le hA hk hqPos
          (show 2≤x by omega) hqLog hLower hRealGap
        have hRecipB : ‖(1:ℂ)/b‖ ≤ (4/3)*F :=
          (norm_one_div_le_four_thirds_of_three_quarters_le_re hLower).trans
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hFone (by norm_num : (0:ℝ)≤4/3))
        have hRefl : ‖K (1-b)‖ ≤ 32*F := by
          exact (by simpa only [K,Complex.ofReal_natCast] using
            norm_reflectedCpowDifferenceQuotient_le hxOne hIm hLower hUpper :
            ‖K (1-b)‖ ≤ (x:ℝ)^(1/4:ℝ)*log x).trans
              (BombieriVinogradov.RealAnalysis.quarterPower_log_le_secondary_decay hxReal haHalf)
        have hWsplit : W = -exceptionalZeroContribution x (some b)+(1:ℂ)/b-K (1-b) := by
          change -K b-K (1-b) = _
          simp only [K,exceptionalZeroContribution,sub_div]
          ring
        rw [hWsplit]
        calc
          _ ≤ ‖-exceptionalZeroContribution x (some b)+(1:ℂ)/b‖+‖K (1-b)‖ := norm_sub_le _ _
          _ ≤ ‖exceptionalZeroContribution x (some b)‖+‖(1:ℂ)/b‖+‖K (1-b)‖ := by
            have hTriangle := norm_add_le (-exceptionalZeroContribution x (some b)) ((1:ℂ)/b)
            rw [norm_neg] at hTriangle
            exact add_le_add hTriangle le_rfl
          _ ≤ Kexc*F+(4/3)*F+32*F := add_le_add (add_le_add hPower hRecipB) hRefl
          _ = _ := by ring
    have hIdentity : ψ = (ψ+(S.map K).sum-W)-(S.map K).sum+W := by ring
    calc
      ‖ψ‖ = ‖(ψ+(S.map K).sum-W)-(S.map K).sum+W‖ := congrArg norm hIdentity
      _ ≤ ‖ψ+(S.map K).sum-W‖+‖(S.map K).sum‖+‖W‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ Kremainder*F+Kzero*F+(Kexc+4/3+32)*F := add_le_add (add_le_add hFormulaF hSum) hW
      _ = Ktotal*F := by dsimp [Ktotal]; ring
      _ ≤ (Ktotal+Ksmall)*F := mul_le_mul_of_nonneg_right (by linarith) hF
  · exact (norm_characterChebyshevSum_le_boundedHeight ha.le χ (show 2≤x by omega) hSmall).trans
      (mul_le_mul_of_nonneg_right (show Ksmall≤Ktotal+Ksmall by linarith) hF)

namespace H2AnalyticResidueTransfer

/-! Transfer a Siegel–Walfisz estimate to the required prime-residue bound. -/
-- Credit: @ZJU-LAPUTA
-- Includes adapted Apache-2.0 material from Bombieri-Vinogradov in Lean 0.1.4.
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
section
namespace TwinH2.PrimeConditions
private theorem totient_square_bounds (n : ℕ) :
    (n % 2 = 1 → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp]
      have hp1 : 1 ≤ p ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      have hpk : p ^ k ≤ (p ^ k) ^ 2 := by nlinarith
      by_cases hp2 : p = 2
      · subst p
        constructor
        · intro hodd
          simp [pow_succ, Nat.mul_mod] at hodd
        · simp only [Nat.reduceSub, mul_one, pow_succ]
          nlinarith
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
        have hbase : p ≤ (p - 1) ^ 2 := by nlinarith
        have hprod := Nat.mul_le_mul hpk hbase
        have hbound : p ^ (k + 1) ≤ (p ^ k * (p - 1)) ^ 2 := by
          rw [pow_succ]
          nlinarith [hprod]
        exact ⟨fun _ => hbound, by omega⟩
  | coprime m n hm hn hmn ihm ihn =>
    rw [Nat.totient_mul hmn]
    have hoddm (ho : (m * n) % 2 = 1) : m % 2 = 1 := by
      have hlt := Nat.mod_lt m (by omega : 0 < 2)
      by_contra h
      have hz : m % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at ho
    have hoddn (ho : (m * n) % 2 = 1) : n % 2 = 1 := by
      have hlt := Nat.mod_lt n (by omega : 0 < 2)
      by_contra h
      have hz : n % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at ho
    constructor
    · intro ho
      have hprod := Nat.mul_le_mul (ihm.1 (hoddm ho)) (ihn.1 (hoddn ho))
      simpa [mul_pow] using hprod
    · by_cases hm0 : m % 2 = 0
      · have hn1 : n % 2 = 1 := by
          have hlt := Nat.mod_lt n (by omega : 0 < 2)
          by_contra h
          have hn0 : n % 2 = 0 := by omega
          exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2)
            (Nat.dvd_of_mod_eq_zero hm0) (Nat.dvd_of_mod_eq_zero hn0) hmn
        have hprod := Nat.mul_le_mul ihm.2 (ihn.1 hn1)
        nlinarith [hprod]
      · have hm1 : m % 2 = 1 := by
          have := Nat.mod_lt m (by omega : 0 < 2)
          omega
        have hprod := Nat.mul_le_mul (ihm.1 hm1) ihn.2
        nlinarith [hprod]
theorem le_two_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (totient_square_bounds n).2
theorem reciprocal_totient_le_two_div_sqrt {q : ℕ} (hq : 0 < q) :
    (1 : ℝ) / q.totient ≤ 2 / Real.sqrt q := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hqR
  have hbound : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
    exact_mod_cast le_two_totient_sq q
  have hsquare := Real.sq_sqrt hqR.le
  have hroot : Real.sqrt q ≤ 2 * (q.totient : ℝ) := by nlinarith
  exact (div_le_div_iff₀ hφ hs).2 (by simpa using hroot)
end TwinH2.PrimeConditions
end
section
section
open ArithmeticFunction hiding log
open _root_.Nat hiding log
open Finset Topology
open BigOperators Filter Real Classical Asymptotics
open _root_.Real
open MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.Omega Chebyshev
open Classical in
noncomputable def pi (x : ℝ) : ℝ :=
  Nat.primeCounting ⌊x⌋₊
end
end
section
section
noncomputable def Real.primeCountingZMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard
namespace BombieriVinogradov
noncomputable def primeCounting (x : ℝ) : ℝ :=
  pi x
end BombieriVinogradov
end
end
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
noncomputable def psiGlobal (x : Nat) : Real :=
  Finset.sum (Finset.Icc 1 x) ArithmeticFunction.vonMangoldt
noncomputable def psiProgression (x N : Nat) (a : ZMod N) : Real :=
  Finset.sum (Finset.Icc 1 x)
    (fun n => if a = (n : ZMod N) then ArithmeticFunction.vonMangoldt n else 0)
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.PrimeCountingConversion
noncomputable def thetaGlobalNat (N : Nat) : Real :=
  Finset.sum (Finset.Icc 1 N) (fun n => if n.Prime then Real.log (n : Real) else 0)
noncomputable def thetaProgressionNat (N q : Nat) (a : ZMod q) : Real :=
  Finset.sum (Finset.Icc 1 N)
    (fun n : Nat => if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0)
def primeProgressionNat (N q : Nat) (a : ZMod q) : Nat :=
  ((Finset.Icc 1 N).filter (fun n : Nat => And n.Prime ((n : ZMod q) = a))).card
def primeGlobalNat (N : Nat) : Nat :=
  ((Finset.Icc 1 N).filter Nat.Prime).card
noncomputable def centeredPsiCoefficient (n q : Nat) (a : ZMod q) : Real :=
  (if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
    ArithmeticFunction.vonMangoldt n / (q.totient : Real)
noncomputable def centeredThetaCoefficient (n q : Nat) (a : ZMod q) : Real :=
  (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) -
    (if n.Prime then Real.log (n : Real) else 0) / (q.totient : Real)
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeGlobalNat_eq_primeCounting (N : Nat) :
    primeGlobalNat N = N.primeCounting := by
  unfold primeGlobalNat
  calc
    ((Finset.Icc 1 N).filter Nat.Prime).card = N.primesLE.card :=
      congrArg Finset.card (Nat.primesLE_eq_filter_Icc_one N).symm
    _ = N.primeCounting := Nat.primesLE_card_eq_primeCounting N
theorem primeProgressionNat_eq_primeCountingZMod {x : Real} (hx : 0 <= x)
    (q : Nat) (a : ZMod q) :
    primeProgressionNat (Nat.floor x) q a = Real.primeCountingZMod x q a := by
  let S : Set Nat := {n | And n.Prime (And ((n : ZMod q) = a) ((n : Real) <= x))}
  have hSubset : S <= Set.Iic (Nat.floor x) := by
    intro n hn
    exact Nat.le_floor hn.2.2
  have hFinite : S.Finite := (Set.finite_Iic (Nat.floor x)).subset hSubset
  have hSet : {n : Nat | And n.Prime
      (And ((n : ZMod q) = a) ((n : Real) <= x))} = S := by rfl
  unfold Real.primeCountingZMod
  rw [hSet, Set.ncard_eq_toFinset_card S hFinite]
  unfold primeProgressionNat
  apply congrArg Finset.card
  ext n
  rw [hFinite.mem_toFinset]
  apply Iff.intro
  case mp =>
    intro hn
    have hData := Finset.mem_filter.mp hn
    have hRange := Finset.mem_Icc.mp hData.1
    have hnCast : (n : Real) <= (Nat.floor x : Real) := Nat.cast_le.mpr hRange.2
    exact And.intro hData.2.1
      (And.intro hData.2.2 (hnCast.trans (Nat.floor_le hx)))
  case mpr =>
    intro hn
    have hUpper : n <= Nat.floor x := Nat.le_floor hn.2.2
    exact Finset.mem_filter.mpr
      (And.intro (Finset.mem_Icc.mpr (And.intro hn.1.one_le hUpper))
        (And.intro hn.1 hn.2.1))
end BombieriVinogradov.PrimeCountingConversion
end
section
section
open Finset Nat Real
open _root_.Real
namespace BombieriVinogradov
noncomputable def primeDiscrepancy (x : Real) (q : Nat) (a : (ZMod q)ˣ) : Real :=
  |(Real.primeCountingZMod x q a : Real) - primeCounting x / q.totient|
end BombieriVinogradov
end
end
section
open Filter Finset
open BombieriVinogradov.PrimeCountingConversion
namespace TwinH2.PrimeConditions
theorem primeProgressionNat_le_div_add_one (N q : ℕ) (a : ZMod q) :
    primeProgressionNat N q a ≤ N / q + 1 := by
  classical
  let S := (Icc 1 N).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a)
  have hinj : Set.InjOn (fun n : ℕ => n / q) S := by
    intro m hm n hn he
    have hcast : (m : ZMod q) = n :=
      (mem_filter.mp hm).2.2.trans (mem_filter.mp hn).2.2.symm
    have hmod : m % q = n % q := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
    change m / q = n / q at he
    calc
      m = m % q + q * (m / q) := (Nat.mod_add_div m q).symm
      _ = n % q + q * (n / q) := by rw [hmod, he]
      _ = n := Nat.mod_add_div n q
  have himage : S.image (fun n => n / q) ⊆ range (N / q + 1) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
  calc
    primeProgressionNat N q a = S.card := rfl
    _ = (S.image (fun n => n / q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (N / q + 1)).card := card_le_card himage
    _ = _ := card_range _
theorem primeGlobalNat_le (N : ℕ) : primeGlobalNat N ≤ N := by
  unfold primeGlobalNat
  calc
    _ ≤ (Icc 1 N).card := card_filter_le _ _
    _ = N := by simp
theorem primeCounting_le {x : ℝ} (hx : 0 ≤ x) :
    BombieriVinogradov.primeCounting x ≤ x := by
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x
  rw [← primeGlobalNat_eq_primeCounting]
  exact (Nat.cast_le.mpr (primeGlobalNat_le _)).trans (Nat.floor_le hx)
theorem primeCountingZMod_le {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q)
    (a : ZMod q) :
    (Real.primeCountingZMod x q a : ℝ) ≤ x / q + 1 := by
  rw [← primeProgressionNat_eq_primeCountingZMod hx]
  have hn := Nat.mul_le_mul_left q (primeProgressionNat_le_div_add_one ⌊x⌋₊ q a)
  have hd := Nat.mul_div_le ⌊x⌋₊ q
  have hb : q * primeProgressionNat ⌊x⌋₊ q a ≤ ⌊x⌋₊ + q := by
    nlinarith
  have hcast : (q : ℝ) * primeProgressionNat ⌊x⌋₊ q a ≤ x + q :=
    (by exact_mod_cast hb : (q : ℝ) * primeProgressionNat ⌊x⌋₊ q a ≤
      (⌊x⌋₊ : ℝ) + q).trans (add_le_add (Nat.floor_le hx) le_rfl)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hh : (primeProgressionNat ⌊x⌋₊ q a : ℝ) ≤ (x + (q : ℝ)) / q :=
    (le_div_iff₀ hqR).2 (by simpa [mul_comm] using hcast)
  calc
    _ ≤ (x + q) / q := hh
    _ = x / q + 1 := by field_simp
theorem log_rpow_le_rpow_eventually (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ A ≤ x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop A hδ).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hb hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) A),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) δ), one_mul] using hb
end TwinH2.PrimeConditions
end
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
noncomputable def maximalWeightedDiscrepancy (X : Real) (q : Nat) : Real :=
  iSup (fun a : Units (ZMod q) => iSup (fun y : Fin (Nat.floor X + 1) =>
    abs (psiProgression y.val q (a : ZMod q) - psiGlobal y.val / (q.totient : Real))))
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Ioc_mul_eq_abel (F g : Nat -> Real) {R Q : Nat} (hRQ : R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n * g n) =
      Finset.sum (Finset.Icc 1 Q) F * g Q -
        Finset.sum (Finset.Icc 1 R) F * g R +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F * (g k - g (k + 1))) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [Finset.sum_Ioc_succ_top hRQ, Finset.sum_Ico_succ_top hRQ,
      Finset.sum_Icc_succ_top (Nat.succ_pos Q), ih]
    ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Icc_div_log_eq_abel (F : Nat -> Real) {N : Nat}
    (hN : 2 <= N) (hOne : F 1 = 0) :
    Finset.sum (Finset.Icc 2 N) (fun n => F n / Real.log (n : Real)) =
      Finset.sum (Finset.Icc 1 N) F / Real.log (N : Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
  have hAbel := sum_Ioc_mul_eq_abel F (fun n => 1 / Real.log (n : Real)) hN
  have hInitial : Finset.sum (Finset.Icc 1 2) F = F 2 := by
    norm_num [Finset.sum_Icc_succ_top, hOne]
  have hIntervals : Finset.Icc 2 N = insert 2 (Finset.Ioc 2 N) :=
    (Finset.Ioc_insert_left hN).symm
  calc
    Finset.sum (Finset.Icc 2 N) (fun n => F n / Real.log (n : Real)) =
        F 2 / Real.log ((2 : Nat) : Real) +
          Finset.sum (Finset.Ioc 2 N) (fun n => F n / Real.log (n : Real)) := by
      rw [hIntervals, Finset.sum_insert]
      simp
    _ = F 2 / Real.log ((2 : Nat) : Real) +
        Finset.sum (Finset.Ioc 2 N) (fun n => F n * (1 / Real.log (n : Real))) := by
      apply congrArg (fun z : Real => F 2 / Real.log ((2 : Nat) : Real) + z)
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = F 2 / Real.log ((2 : Nat) : Real) +
        (Finset.sum (Finset.Icc 1 N) F * (1 / Real.log (N : Real)) -
          Finset.sum (Finset.Icc 1 2) F * (1 / Real.log ((2 : Nat) : Real)) +
            Finset.sum (Finset.Ico 2 N) (fun k =>
              Finset.sum (Finset.Icc 1 k) F *
                (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) := by
      congr 1
      simpa only [Nat.cast_add, Nat.cast_one] using hAbel
    _ = Finset.sum (Finset.Icc 1 N) F / Real.log (N : Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
      rw [hInitial]
      ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem log_reciprocal_difference_nonneg {k : Nat} (hk : 2 <= k) :
    0 <= 1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1) := by
  have hkPos : (0 : Real) < (k : Real) := by positivity
  have hLogPos : 0 < Real.log (k : Real) := Real.log_pos (by
    have hkCast : (2 : Real) <= (k : Real) := Nat.cast_le.mpr hk
    linarith)
  have hLogLe : Real.log (k : Real) <= Real.log ((k : Real) + 1) :=
    Real.log_le_log hkPos (by linarith)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hLogPos hLogLe)
theorem sum_log_reciprocal_differences {N : Nat} (hN : 2 <= N) :
    Finset.sum (Finset.Ico 2 N) (fun k =>
      1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)) =
        1 / Real.log (2 : Real) - 1 / Real.log (N : Real) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
theorem abs_sum_Icc_div_log_le (F : Nat -> Real) {N : Nat} {D : Real}
    (hN : 2 <= N) (hOne : F 1 = 0)
    (hBound : forall k : Nat, 1 <= k -> k <= N ->
      abs (Finset.sum (Finset.Icc 1 k) F) <= D) :
    abs (Finset.sum (Finset.Icc 2 N) (fun n => F n / Real.log (n : Real))) <=
      D / Real.log (2 : Real) := by
  have hLogN : 0 < Real.log (N : Real) := Real.log_pos (by
    have hNCast : (2 : Real) <= (N : Real) := Nat.cast_le.mpr hN
    linarith)
  rw [sum_Icc_div_log_eq_abel F hN hOne]
  calc
    abs (Finset.sum (Finset.Icc 1 N) F / Real.log (N : Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) <=
      abs (Finset.sum (Finset.Icc 1 N) F / Real.log (N : Real)) +
        abs (Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) :=
      abs_add_le _ _
    _ <= D / Real.log (N : Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          D * (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
      exact add_le_add (by
        rw [abs_div, abs_of_pos hLogN]
        exact div_le_div_of_nonneg_right
          (hBound N (by linarith) (le_refl N)) hLogN.le) (by
        calc
          abs (Finset.sum (Finset.Ico 2 N) (fun k =>
              Finset.sum (Finset.Icc 1 k) F *
                (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) <=
            Finset.sum (Finset.Ico 2 N) (fun k =>
              abs (Finset.sum (Finset.Icc 1 k) F *
                (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) :=
              Finset.abs_sum_le_sum_abs _ _
          _ <= Finset.sum (Finset.Ico 2 N) (fun k =>
              D * (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkData := Finset.mem_Ico.mp hk
            have hDiff := log_reciprocal_difference_nonneg hkData.1
            rw [abs_mul, abs_of_nonneg hDiff]
            exact mul_le_mul_of_nonneg_right
              (hBound k (by linarith) hkData.2.le) hDiff)
    _ = D / Real.log (2 : Real) := by
      rw [show Finset.sum (Finset.Ico 2 N) (fun k =>
        D * (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) =
          D * Finset.sum (Finset.Ico 2 N) (fun k =>
            1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)) by
              exact (Finset.mul_sum _ _ _).symm,
        sum_log_reciprocal_differences hN]
      ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_centeredPsiCoefficient (N q : Nat) (a : ZMod q) :
    Finset.sum (Finset.Icc 1 N) (fun n => centeredPsiCoefficient n q a) =
      WeightedBombieriVinogradov.psiProgression N q a -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real) := by
  unfold centeredPsiCoefficient WeightedBombieriVinogradov.psiProgression
    WeightedBombieriVinogradov.psiGlobal
  rw [Finset.sum_sub_distrib, Finset.sum_div]
theorem sum_centeredThetaCoefficient (N q : Nat) (a : ZMod q) :
    Finset.sum (Finset.Icc 1 N) (fun n => centeredThetaCoefficient n q a) =
      thetaProgressionNat N q a - thetaGlobalNat N / (q.totient : Real) := by
  unfold centeredThetaCoefficient thetaProgressionNat thetaGlobalNat
  rw [Finset.sum_sub_distrib, Finset.sum_div]
theorem centeredThetaCoefficient_one (q : Nat) (a : ZMod q) :
    centeredThetaCoefficient 1 q a = 0 := by
  simp [centeredThetaCoefficient]
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_globalPrimeLog_div_log (N : Nat) :
    Finset.sum (Finset.Icc 2 N) (fun n =>
      (if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) =
      (primeGlobalNat N : Real) := by
  have hSets : (Finset.Icc 2 N).filter Nat.Prime =
      (Finset.Icc 1 N).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    apply Iff.intro
    case mp =>
      intro h
      exact And.intro (And.intro (by linarith) h.1.2) h.2
    case mpr =>
      intro h
      exact And.intro (And.intro h.2.two_le h.1.2) h.2
  have hRewrite : Finset.sum (Finset.Icc 2 N) (fun n =>
      (if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) =
      Finset.sum (Finset.Icc 2 N) (fun n =>
        if n.Prime then Real.log (n : Real) / Real.log (n : Real) else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : n.Prime
    case pos => simp [h]
    case neg => simp [h]
  calc
    Finset.sum (Finset.Icc 2 N) (fun n =>
        (if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) =
      Finset.sum ((Finset.Icc 2 N).filter Nat.Prime)
        (fun n => Real.log (n : Real) / Real.log (n : Real)) := by
          rw [hRewrite, Finset.sum_filter]
    _ = Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun n => (1 : Real)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnPrime := (Finset.mem_filter.mp hn).2
      have hLogPos : 0 < Real.log (n : Real) := by
        apply Real.log_pos
        have hnRaw : (((2 : Nat) : Real) <= (n : Real)) := Nat.cast_le.mpr hnPrime.two_le
        have hnTwo : (2 : Real) <= (n : Real) := by
          simpa only [Nat.cast_ofNat] using hnRaw
        linarith
      exact div_self (ne_of_gt hLogPos)
    _ = (((Finset.Icc 2 N).filter Nat.Prime).card : Real) := by simp
    _ = (((Finset.Icc 1 N).filter Nat.Prime).card : Real) := by rw [hSets]
    _ = (primeGlobalNat N : Real) := by rfl
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_progressionPrimeLog_div_log {N q : Nat} (a : ZMod q) :
    Finset.sum (Finset.Icc 2 N) (fun n =>
      (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
        Real.log (n : Real)) = (primeProgressionNat N q a : Real) := by
  let P : Nat -> Prop := fun n => And n.Prime ((n : ZMod q) = a)
  have hSets : (Finset.Icc 2 N).filter P = (Finset.Icc 1 N).filter P := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    apply Iff.intro
    case mp =>
      intro h
      exact And.intro (And.intro (by linarith) h.1.2) h.2
    case mpr =>
      intro h
      exact And.intro (And.intro h.2.1.two_le h.1.2) h.2
  have hRewrite : Finset.sum (Finset.Icc 2 N) (fun n =>
      (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
        Real.log (n : Real)) = Finset.sum (Finset.Icc 2 N) (fun n =>
      if P n then Real.log (n : Real) / Real.log (n : Real) else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : P n
    case pos => simp [P, h]
    case neg => simp [P, h]
  calc
    Finset.sum (Finset.Icc 2 N) (fun n =>
        (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
          Real.log (n : Real)) =
      Finset.sum ((Finset.Icc 2 N).filter P)
        (fun n => Real.log (n : Real) / Real.log (n : Real)) := by
          rw [hRewrite, Finset.sum_filter]
    _ = Finset.sum ((Finset.Icc 2 N).filter P) (fun n => (1 : Real)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnPrime := (Finset.mem_filter.mp hn).2.1
      have hLogPos : 0 < Real.log (n : Real) := by
        apply Real.log_pos
        have hnRaw : (((2 : Nat) : Real) <= (n : Real)) := Nat.cast_le.mpr hnPrime.two_le
        have hnTwo : (2 : Real) <= (n : Real) := by
          simpa only [Nat.cast_ofNat] using hnRaw
        linarith
      exact div_self (ne_of_gt hLogPos)
    _ = (((Finset.Icc 2 N).filter P).card : Real) := by simp
    _ = (((Finset.Icc 1 N).filter P).card : Real) := by rw [hSets]
    _ = (primeProgressionNat N q a : Real) := by rfl
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_centeredTheta_div_log {N q : Nat} (a : ZMod q) :
    Finset.sum (Finset.Icc 2 N)
      (fun n => centeredThetaCoefficient n q a / Real.log (n : Real)) =
      (primeProgressionNat N q a : Real) -
        (primeGlobalNat N : Real) / (q.totient : Real) := by
  unfold centeredThetaCoefficient
  calc
    Finset.sum (Finset.Icc 2 N) (fun n =>
        ((if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) -
          (if n.Prime then Real.log (n : Real) else 0) / (q.totient : Real)) /
            Real.log (n : Real)) =
      Finset.sum (Finset.Icc 2 N) (fun n =>
        (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
          Real.log (n : Real) -
        ((if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) /
          (q.totient : Real)) := by
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = Finset.sum (Finset.Icc 2 N) (fun n =>
        (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
          Real.log (n : Real)) -
      Finset.sum (Finset.Icc 2 N) (fun n =>
        ((if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) /
          (q.totient : Real)) := by rw [Finset.sum_sub_distrib]
    _ = (primeProgressionNat N q a : Real) -
        (primeGlobalNat N : Real) / (q.totient : Real) := by
      rw [show Finset.sum (Finset.Icc 2 N) (fun n =>
        ((if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) /
          (q.totient : Real)) =
        Finset.sum (Finset.Icc 2 N) (fun n =>
          (if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) /
            (q.totient : Real) from by rw [Finset.sum_div],
        sum_progressionPrimeLog_div_log a, sum_globalPrimeLog_div_log N]
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem abs_sum_centeredPsiCoefficient_le_maximal {X : Real} {q k : Nat}
    (a : Units (ZMod q)) (hk : k <= Nat.floor X) :
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q := by
  let F : Units (ZMod q) -> Real := fun u =>
    iSup (fun y : Fin (Nat.floor X + 1) =>
      abs (WeightedBombieriVinogradov.psiProgression y.val q (u : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real)))
  let H : Fin (Nat.floor X + 1) -> Real := fun y =>
    abs (WeightedBombieriVinogradov.psiProgression y.val q (a : ZMod q) -
      WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real))
  let y : Fin (Nat.floor X + 1) :=
    { val := k, isLt := Nat.lt_succ_of_le hk }
  unfold WeightedBombieriVinogradov.maximalWeightedDiscrepancy
  change abs (Finset.sum (Finset.Icc 1 k)
    (fun n => centeredPsiCoefficient n q (a : ZMod q))) <= iSup F
  calc
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) = H y := by
        dsimp [H, y]
        rw [sum_centeredPsiCoefficient]
    _ <= iSup H := le_ciSup (Set.finite_range H).bddAbove y
    _ = F a := by rfl
    _ <= iSup F := le_ciSup (Set.finite_range F).bddAbove a
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem psiGlobal_eq_chebyshevPsi (N : Nat) :
    WeightedBombieriVinogradov.psiGlobal N = Chebyshev.psi (N : Real) := by
  unfold WeightedBombieriVinogradov.psiGlobal Chebyshev.psi
  simp only [Nat.floor_natCast]
  apply Finset.sum_congr
  exact Finset.Icc_succ_left_eq_Ioc 0 N
  intro n hn
  rfl
theorem thetaGlobalNat_eq_chebyshevTheta (N : Nat) :
    thetaGlobalNat N = Chebyshev.theta (N : Real) := by
  unfold thetaGlobalNat Chebyshev.theta
  simp only [Nat.floor_natCast, Finset.sum_filter]
  apply Finset.sum_congr
  exact Finset.Icc_succ_left_eq_Ioc 0 N
  intro n hn
  rfl
theorem progression_primePower_error_bounds (N q : Nat) (a : ZMod q) :
    And (0 <= WeightedBombieriVinogradov.psiProgression N q a -
      thetaProgressionNat N q a)
      (WeightedBombieriVinogradov.psiProgression N q a - thetaProgressionNat N q a <=
        WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) := by
  have hProgression : WeightedBombieriVinogradov.psiProgression N q a -
      thetaProgressionNat N q a =
        Finset.sum (Finset.Icc 1 N) (fun n =>
          if And (Not n.Prime) (a = (n : ZMod q))
          then ArithmeticFunction.vonMangoldt n else 0) := by
    unfold WeightedBombieriVinogradov.psiProgression thetaProgressionNat
    calc
      Finset.sum (Finset.Icc 1 N)
          (fun n => if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
          Finset.sum (Finset.Icc 1 N) (fun n =>
            if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) =
        Finset.sum (Finset.Icc 1 N) (fun n =>
          (if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
            (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0)) := by
          rw [Finset.sum_sub_distrib]
      _ = Finset.sum (Finset.Icc 1 N) (fun n =>
          if And (Not n.Prime) (a = (n : ZMod q))
          then ArithmeticFunction.vonMangoldt n else 0) := by
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hp : n.Prime
        case pos => simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp, eq_comm]
        case neg => simp [hp, eq_comm]
  have hGlobal : WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N =
      Finset.sum (Finset.Icc 1 N) (fun n =>
        if Not n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
    unfold WeightedBombieriVinogradov.psiGlobal thetaGlobalNat
    calc
      Finset.sum (Finset.Icc 1 N) ArithmeticFunction.vonMangoldt -
          Finset.sum (Finset.Icc 1 N)
            (fun n => if n.Prime then Real.log (n : Real) else 0) =
        Finset.sum (Finset.Icc 1 N) (fun n =>
          ArithmeticFunction.vonMangoldt n -
            (if n.Prime then Real.log (n : Real) else 0)) := by
          rw [Finset.sum_sub_distrib]
      _ = Finset.sum (Finset.Icc 1 N) (fun n =>
          if Not n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hp : n.Prime
        case pos => simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
        case neg => simp [hp]
  rw [hProgression, hGlobal]
  refine And.intro (Finset.sum_nonneg (fun n hn => by
    split <;> positivity)) ?_
  apply Finset.sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  case pos => simp [hp]
  case neg =>
    by_cases ha : a = (n : ZMod q)
    case pos => simp [hp, ha]
    case neg => simp [hp, ha, ArithmeticFunction.vonMangoldt_nonneg]
theorem progression_primePower_error_le {N q : Nat} (a : ZMod q) (hN : 1 <= N) :
    WeightedBombieriVinogradov.psiProgression N q a - thetaProgressionNat N q a <=
      2 * Real.sqrt (N : Real) * Real.log (N : Real) := by
  have hGlobal := (progression_primePower_error_bounds N q a).2
  rw [psiGlobal_eq_chebyshevPsi, thetaGlobalNat_eq_chebyshevTheta] at hGlobal
  have hNRaw : (((1 : Nat) : Real) <= (N : Real)) := Nat.cast_le.mpr hN
  have hNReal : (1 : Real) <= (N : Real) := by simpa only [Nat.cast_one] using hNRaw
  exact hGlobal.trans (Chebyshev.psi_sub_theta_le hNReal)
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem global_primePower_error_bounds {N : Nat} (hN : 1 <= N) :
    And (0 <= WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N)
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N <=
        2 * Real.sqrt (N : Real) * Real.log (N : Real)) := by
  rw [psiGlobal_eq_chebyshevPsi, thetaGlobalNat_eq_chebyshevTheta]
  have hNRaw : (((1 : Nat) : Real) <= (N : Real)) := Nat.cast_le.mpr hN
  have hNReal : (1 : Real) <= (N : Real) := by simpa only [Nat.cast_one] using hNRaw
  exact And.intro (sub_nonneg.mpr (Chebyshev.theta_le_psi (N : Real)))
    (Chebyshev.psi_sub_theta_le hNReal)
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem abs_sum_centeredThetaCoefficient_le {X : Real} {q N : Nat}
    (a : Units (ZMod q)) (hX : 3 <= X) (hq : 1 <= q)
    (hN : 1 <= N) (hNX : N <= Nat.floor X) :
    abs (Finset.sum (Finset.Icc 1 N)
      (fun n => centeredThetaCoefficient n q (a : ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X := by
  have hXPos : 0 < X := by linarith
  have hNPos : (0 : Real) < (N : Real) := by
    have hNRaw : (((1 : Nat) : Real) <= (N : Real)) := Nat.cast_le.mpr hN
    have hNOne : (1 : Real) <= (N : Real) := by
      simpa only [Nat.cast_one] using hNRaw
    linarith
  have hNXCast : (N : Real) <= X := by
    have hFloorCast : (N : Real) <= (Nat.floor X : Real) := Nat.cast_le.mpr hNX
    exact hFloorCast.trans (Nat.floor_le hXPos.le)
  have hErrorScale :
      2 * Real.sqrt (N : Real) * Real.log (N : Real) <=
        2 * Real.sqrt X * Real.log X := by
    gcongr
  have hProgression := progression_primePower_error_bounds N q (a : ZMod q)
  have hProgressionX := (progression_primePower_error_le (a : ZMod q) hN).trans hErrorScale
  have hGlobal := global_primePower_error_bounds hN
  have hGlobalX := hGlobal.2.trans hErrorScale
  have hPhiNat : 1 <= q.totient :=
    Nat.totient_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hPhiRaw : (((1 : Nat) : Real) <= (q.totient : Real)) := Nat.cast_le.mpr hPhiNat
  have hPhiOne : (1 : Real) <= (q.totient : Real) := by
    simpa only [Nat.cast_one] using hPhiRaw
  have hPhiPos : (0 : Real) < (q.totient : Real) := by linarith
  have hGlobalDiv :
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient : Real) <=
        2 * Real.sqrt X * Real.log X :=
    (div_le_self hGlobal.1 hPhiOne).trans hGlobalX
  have hPsi := abs_sum_centeredPsiCoefficient_le_maximal (X := X)
    (q := q) a hNX
  rw [sum_centeredThetaCoefficient]
  rw [sum_centeredPsiCoefficient] at hPsi
  have hRelation : thetaProgressionNat N q (a : ZMod q) -
      thetaGlobalNat N / (q.totient : Real) =
        (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) -
        (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          thetaProgressionNat N q (a : ZMod q)) +
        (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient : Real) := by ring
  rw [hRelation]
  have hAbs : abs ((WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) -
      (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
        thetaProgressionNat N q (a : ZMod q)) +
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
        (q.totient : Real)) <=
      abs (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) +
      (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
        thetaProgressionNat N q (a : ZMod q)) +
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
        (q.totient : Real) := by
    calc
      _ <= abs ((WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) -
        (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          thetaProgressionNat N q (a : ZMod q))) +
        abs ((WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient : Real)) := abs_add_le _ _
      _ <= (abs (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) +
        abs (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          thetaProgressionNat N q (a : ZMod q))) +
        abs ((WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient : Real)) := by
        exact add_le_add (abs_sub _ _) (le_refl _)
      _ = _ := by
        rw [abs_of_nonneg hProgression.1, abs_div, abs_of_nonneg hGlobal.1,
          abs_of_pos hPhiPos]
  linarith
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeNatDiscrepancy_le {X : Real} {q : Nat}
    (a : Units (ZMod q)) (hX : 3 <= X) (hq : 1 <= q) :
    abs ((primeProgressionNat (Nat.floor X) q (a : ZMod q) : Real) -
      (primeGlobalNat (Nat.floor X) : Real) / (q.totient : Real)) <=
      (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X) / Real.log (2 : Real) := by
  have hTwoThree : (2 : Real) <= 3 := by norm_num
  have hFloor : 2 <= Nat.floor X := Nat.le_floor (hTwoThree.trans hX)
  rw [Eq.symm (sum_centeredTheta_div_log (N := Nat.floor X)
    (q := q) (a : ZMod q))]
  exact RealAnalysis.abs_sum_Icc_div_log_le
    (fun n => centeredThetaCoefficient n q (a : ZMod q)) hFloor
    (centeredThetaCoefficient_one q (a : ZMod q)) (by
      intro k hk hkFloor
      exact abs_sum_centeredThetaCoefficient_le a hX hq hk hkFloor)
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeDiscrepancy_le {X : Real} {q : Nat}
    (a : Units (ZMod q)) (hX : 3 <= X) (hq : 1 <= q) :
    primeDiscrepancy X q a <=
      (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X) / Real.log (2 : Real) := by
  have hXNonneg : 0 <= X := le_trans (by norm_num) hX
  have hBound := primeNatDiscrepancy_le a hX hq
  rw [primeProgressionNat_eq_primeCountingZMod hXNonneg q (a : ZMod q),
    primeGlobalNat_eq_primeCounting] at hBound
  simpa only [primeDiscrepancy, primeCounting, pi] using hBound
end BombieriVinogradov.PrimeCountingConversion
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
def primitiveCharacters (q : Nat) : Finset (DirichletCharacter Complex q) := by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
def psiCharacterSum (y q : Nat) (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Icc 1 y,
    (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)
def maximalPsiNorm (x : Real) {q : Nat}
    (chi : DirichletCharacter Complex q) : Real :=
  (range (⌊x⌋₊ + 1)).sup' (by simp) fun y => ‖psiCharacterSum y q chi‖
end BombieriVinogradov.VaughanMeanValue
end
end
section
open scoped Classical
namespace BombieriVinogradov.WeightedBombieriVinogradov
noncomputable def nonprincipalPrimitiveMaximalSum (X : Real) (q : Nat) : Real :=
  Finset.sum ((LargeSieve.primitiveCharacters q).erase 1)
    (fun chi => VaughanMeanValue.maximalPsiNorm X chi)
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.VaughanMeanValue
theorem norm_psiCharacterSum_le_maximalPsiNorm {X : Real} {y q : Nat}
    (chi : _root_.DirichletCharacter Complex q) (hy : y <= Nat.floor X) :
    norm (psiCharacterSum y q chi) <= maximalPsiNorm X chi := by
  unfold maximalPsiNorm
  exact Finset.le_sup' (fun n => norm (psiCharacterSum n q chi))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hy))
theorem maximalPsiNorm_nonneg (X : Real) {q : Nat}
    (chi : _root_.DirichletCharacter Complex q) : 0 <= maximalPsiNorm X chi :=
  (norm_nonneg (psiCharacterSum 0 q chi)).trans
    (norm_psiCharacterSum_le_maximalPsiNorm chi (Nat.zero_le _))
end BombieriVinogradov.VaughanMeanValue
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.SiegelWalfisz
def characterChebyshevSum {N : Nat} (x : Nat)
    (chi : DirichletCharacter Complex N) : Complex :=
  BombieriVinogradov.VaughanMeanValue.psiCharacterSum x N chi
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.RealAnalysis
theorem pow_mul_exp_neg_le_factorial {u : Real} (hu : 0 <= u) (n : Nat) :
    u ^ n * Real.exp (-u) <= (Nat.factorial n : Real) := by
  have hFactorial : 0 < (Nat.factorial n : Real) :=
    Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hFactorialNe : Ne (Nat.factorial n : Real) 0 := ne_of_gt hFactorial
  have hExpNe : Ne (Real.exp u) 0 := ne_of_gt (Real.exp_pos u)
  have hTaylor := Real.pow_div_factorial_le_exp u hu n
  have hBound := mul_le_mul_of_nonneg_right hTaylor
    (show 0 <= (Nat.factorial n : Real) * Real.exp (-u) by positivity)
  calc
    u ^ n * Real.exp (-u) =
        (u ^ n / (Nat.factorial n : Real)) *
          ((Nat.factorial n : Real) * Real.exp (-u)) := by field_simp
    _ <= Real.exp u * ((Nat.factorial n : Real) * Real.exp (-u)) := hBound
    _ = (Nat.factorial n : Real) := by
      rw [Real.exp_neg]
      field_simp
theorem pow_mul_exp_neg_mul_le_factorial_div_pow
    {a t : Real} (ha : 0 < a) (ht : 0 <= t) (n : Nat) :
    t ^ n * Real.exp (-(a * t)) <= (Nat.factorial n : Real) / a ^ n := by
  have hPower : 0 < a ^ n := pow_pos ha n
  have hPowerNe : Ne (a ^ n) 0 := ne_of_gt hPower
  have hScaled := pow_mul_exp_neg_le_factorial (show 0 <= a * t by positivity) n
  have hBound := mul_le_mul_of_nonneg_right hScaled
    (show 0 <= 1 / a ^ n by positivity)
  calc
    t ^ n * Real.exp (-(a * t)) =
        ((a * t) ^ n * Real.exp (-(a * t))) * (1 / a ^ n) := by
      rw [mul_pow]
      field_simp
    _ <= (Nat.factorial n : Real) * (1 / a ^ n) := hBound
    _ = (Nat.factorial n : Real) / a ^ n := by ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem primitiveCharacter_ne_one_of_ne_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter, hprimitive]
  simp
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov
theorem exists_primeFactor_pow_with_log_bound
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    exists p k : Nat, And ((N.primeFactors : Set Nat) p)
      (And (0 < k) (And (k <= Nat.log 2 x) (n = p ^ k))) := by
  have hWitness := (isPrimePow_nat_iff_bounded_log n).mp hPrimePow
  let k : Nat := hWitness.choose
  have hkBound : k <= Nat.log 2 n := hWitness.choose_spec.1
  have hkPos : 0 < k := hWitness.choose_spec.2.1
  have hPrimeWitness : exists p : Nat,
      And (p <= n) (And (n = p ^ k) (Nat.Prime p)) := hWitness.choose_spec.2.2
  let p : Nat := hPrimeWitness.choose
  have hPower : n = p ^ k := hPrimeWitness.choose_spec.2.1
  have hPrime : Nat.Prime p := hPrimeWitness.choose_spec.2.2
  have hDiv : Dvd.dvd p N := by
    by_cases h : Dvd.dvd p N
    case pos => exact h
    case neg =>
      have hCoprime : Nat.Coprime p N := hPrime.coprime_iff_not_dvd.mpr h
      have hPowerCoprime : Nat.Coprime (p ^ k) N := hCoprime.pow_left k
      have hNCoprime : Nat.Coprime n N := by
        rw [hPower]
        exact hPowerCoprime
      exact False.elim (hBad hNCoprime)
  have hpMem : (N.primeFactors : Set Nat) p :=
    Nat.mem_primeFactors.mpr (And.intro hPrime (And.intro hDiv hN))
  have hLogMono : Nat.log 2 n <= Nat.log 2 x := Nat.log_mono_right hn
  exact Exists.intro p (Exists.intro k
    (And.intro hpMem (And.intro hkPos (And.intro (hkBound.trans hLogMono) hPower))))
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem badPrimePower_dvd_level_pow_log
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    Dvd.dvd n (N ^ Nat.log 2 x) := by
  have hWitness := exists_primeFactor_pow_with_log_bound hN hn hBad hPrimePow
  let p : Nat := hWitness.choose
  let k : Nat := hWitness.choose_spec.choose
  have hData := hWitness.choose_spec.choose_spec
  have hDiv : Dvd.dvd p N := (Nat.mem_primeFactors.mp hData.1).2.1
  have hExponent : k <= Nat.log 2 x := hData.2.2.1
  have hPower : n = p ^ k := hData.2.2.2
  have hPowerDiv : Dvd.dvd (p ^ k) (N ^ Nat.log 2 x) :=
    pow_dvd_pow_of_dvd_of_le hDiv hExponent
  rw [hPower]
  exact hPowerDiv
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem nonCoprimeMangoldtSum_le_natLog_mul_log
    {N : Nat} (hN : Ne N 0) (x : Nat) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        (Nat.log 2 x : Real) * Real.log N := by
  classical
  let s : Finset Nat := (Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N))
  have hPowerNe : Ne (N ^ Nat.log 2 x) 0 := pow_ne_zero _ hN
  have hCover : forall n : Nat,
      (s.filter (fun m => Ne (ArithmeticFunction.vonMangoldt m) 0) : Set Nat) n ->
        ((N ^ Nat.log 2 x).divisors : Set Nat) n := by
    intro n hn
    have hNonzeroData :
        And ((s : Set Nat) n) (Ne (ArithmeticFunction.vonMangoldt n) 0) :=
      (Finset.mem_filter (s := s) (a := n)
        (p := fun m : Nat => Ne (ArithmeticFunction.vonMangoldt m) 0)).mp hn
    have hBadData :
        And ((Finset.Icc 1 x : Set Nat) n) (Not (Nat.Coprime n N)) :=
      (Finset.mem_filter (s := Finset.Icc 1 x) (a := n)
        (p := fun m : Nat => Not (Nat.Coprime m N))).mp hNonzeroData.1
    have hnLe : n <= x := (Finset.mem_Icc.mp hBadData.1).2
    have hDiv := badPrimePower_dvd_level_pow_log hN hnLe hBadData.2
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hNonzeroData.2)
    exact Nat.mem_divisors.mpr (And.intro hDiv hPowerNe)
  change Finset.sum s ArithmeticFunction.vonMangoldt <= _
  calc
    Finset.sum s ArithmeticFunction.vonMangoldt =
        Finset.sum (s.filter (fun n => Ne (ArithmeticFunction.vonMangoldt n) 0))
          ArithmeticFunction.vonMangoldt :=
      (Finset.sum_filter_ne_zero s).symm
    _ <= Finset.sum (N ^ Nat.log 2 x).divisors ArithmeticFunction.vonMangoldt :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((N ^ Nat.log 2 x : Nat) : Real) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 x : Real) * Real.log N := by
      rw [Nat.cast_pow, Real.log_pow]
end BombieriVinogradov
end
section
namespace BombieriVinogradov.RealAnalysis
theorem natLog_two_le_real_log_div {x : Nat} (hx : 0 < x) :
    (Nat.log 2 x : Real) <= Real.log x / Real.log (2 : Real) := by
  have hxNe : Ne x 0 := by omega
  have hPower : 2 ^ Nat.log 2 x <= x := Nat.pow_log_le_self 2 hxNe
  have hRaw : ((2 ^ Nat.log 2 x : Nat) : Real) <= (x : Real) :=
    Nat.cast_le.mpr hPower
  norm_num only [Nat.cast_pow] at hRaw
  have hLogPower : Real.log ((2 : Real) ^ Nat.log 2 x) <= Real.log x :=
    Real.log_le_log (by positivity) hRaw
  rw [Real.log_pow] at hLogPower
  have hLogTwo : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hLogTwoNe : Ne (Real.log (2 : Real)) 0 := by linarith
  have hCancel :
      (Real.log x / Real.log (2 : Real)) * Real.log (2 : Real) = Real.log x := by
    field_simp [hLogTwoNe]
  nlinarith
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov
theorem nonCoprimeMangoldtSum_le_log_mul_log
    {N x : Nat} (hN : Ne N 0) (hx : 0 < x) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  calc
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt <=
          (Nat.log 2 x : Real) * Real.log N :=
      nonCoprimeMangoldtSum_le_natLog_mul_log hN x
    _ <= (Real.log x / Real.log (2 : Real)) * Real.log N :=
      mul_le_mul_of_nonneg_right (RealAnalysis.natLog_two_le_real_log_div hx)
        (Real.log_natCast_nonneg N)
    _ = Real.log N * Real.log x / Real.log (2 : Real) := by ring
end BombieriVinogradov
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem natCast_sub_primitiveCharacter_eq {N : Nat}
    (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor) =
      if Nat.Coprime n N then 0
      else -chi.primitiveCharacter (n : ZMod chi.conductor) := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    have hInt := chi.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr h)
    have hNat :
        chi.primitiveCharacter (n : ZMod chi.conductor) = chi (n : ZMod N) := by
      simpa only [Int.cast_natCast] using hInt
    rw [hNat]
    ring
  case neg =>
    rw [if_neg h]
    have hZero : chi (n : ZMod N) = 0 :=
      chi.map_nonunit (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
    rw [hZero]
    ring
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem norm_mangoldt_mul_natCast_sub_primitive_le
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    norm ((ArithmeticFunction.vonMangoldt n : Complex) *
      (chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n := by
  rw [natCast_sub_primitiveCharacter_eq]
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h, if_pos h]
    simp only [mul_zero, norm_zero, le_refl]
  case neg =>
    simp only [h, if_false]
    rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (chi.primitiveCharacter.norm_le_one n)
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.VaughanMeanValue
theorem norm_psiCharacterSum_sub_primitive_le_mangoldt
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (x : Nat) :
    norm (psiCharacterSum x N chi -
      psiCharacterSum x chi.conductor chi.primitiveCharacter) <=
        Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
          ArithmeticFunction.vonMangoldt := by
  classical
  unfold psiCharacterSum
  rw [<- Finset.sum_sub_distrib]
  calc
    norm (Finset.sum (Finset.Icc 1 x) (fun n =>
        (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
          (ArithmeticFunction.vonMangoldt n : Complex) *
            chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        Finset.sum (Finset.Icc 1 x) (fun n => norm
          ((ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
            (ArithmeticFunction.vonMangoldt n : Complex) *
              chi.primitiveCharacter (n : ZMod chi.conductor))) := norm_sum_le _ _
    _ <= Finset.sum (Finset.Icc 1 x) (fun n =>
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [<- mul_sub]
      exact DirichletCharacter.norm_mangoldt_mul_natCast_sub_primitive_le chi n
    _ = Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : Nat.Coprime n N
      case pos =>
        have hh : Not (Not (Nat.Coprime n N)) := fun hn => hn h
        rw [if_pos h, if_neg hh]
      case neg => rw [if_neg h, if_pos h]
end BombieriVinogradov.VaughanMeanValue
end
section
namespace BombieriVinogradov.RealAnalysis
theorem pow_mul_exp_quadratic_le_factorial_div_pow
    {r b a t : Real} (hr : 0 <= r) (hb : 0 < b)
    (hRate : a + b <= r) (ht : 1 <= t) (n : Nat) :
    t ^ n * Real.exp (-r * t ^ 2 + a * t) <=
      (Nat.factorial n : Real) / b ^ n := by
  have htNonneg : 0 <= t := by linarith
  have hSquare : t <= t ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ht htNonneg
    nlinarith
  have hR := mul_le_mul_of_nonneg_left hSquare hr
  have hAB := mul_le_mul_of_nonneg_right hRate htNonneg
  have hDecay : Real.exp (-r * t ^ 2 + a * t) <= Real.exp (-(b * t)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hTaylor := pow_mul_exp_neg_mul_le_factorial_div_pow hb htNonneg n
  exact (mul_le_mul_of_nonneg_left hDecay (show 0 <= t ^ n by positivity)).trans hTaylor
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.VaughanMeanValue
theorem norm_psiCharacterSum_le_mul_log
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (x : Nat) :
    norm (psiCharacterSum x N chi) <= (x : Real) * Real.log x := by
  unfold psiCharacterSum
  calc
    norm (Finset.sum (Finset.Icc 1 x) (fun n =>
        (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N))) <=
        Finset.sum (Finset.Icc 1 x) (fun _ => Real.log x) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro n hn
      have hBounds := Finset.mem_Icc.mp hn
      have hnPos : (0 : Real) < (n : Real) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hBounds.1)
      have hnLe : (n : Real) <= (x : Real) := Nat.cast_le.mpr hBounds.2
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (chi.norm_le_one n)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnPos hnLe))
    _ = (x : Real) * Real.log x := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
end BombieriVinogradov.VaughanMeanValue
end
section
namespace BombieriVinogradov.SiegelWalfisz
class SiegelWalfiszEvidence : Prop where
  bound :
    exists a : Real, And (0 < a)
      (forall A : Real, 0 < A -> exists C : Real, And (0 < C)
        (forall {N : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N),
          Ne chi 1 -> forall {x : Nat}, 2 <= x ->
            (N : Real) <= (Real.log x) ^ A ->
              norm (characterChebyshevSum x chi) <=
                C * ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x))))))
section
variable [h2EndpointInstance : BombieriVinogradov.SiegelWalfisz.SiegelWalfiszEvidence]
include h2EndpointInstance
theorem siegel_walfisz :
    exists a : Real, And (0 < a)
      (forall A : Real, 0 < A -> exists C : Real, And (0 < C)
        (forall {N : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N),
          Ne chi 1 -> forall {x : Nat}, 2 <= x ->
            (N : Real) <= (Real.log x) ^ A ->
              norm (characterChebyshevSum x chi) <=
                C * ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))))) := h2EndpointInstance.bound
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.RealAnalysis
theorem rpow_le_rpow_twice_of_le_two_mul {L m B : Real}
    (hL : 4 <= L) (hm : L <= 2 * m) (hB : 0 <= B) :
    L ^ B <= m ^ (2 * B) := by
  have hLNonneg : 0 <= L := by linarith
  have hmNonneg : 0 <= m := by linarith
  have hmTwo : 2 <= m := by linarith
  have hProduct := mul_le_mul_of_nonneg_right hmTwo hmNonneg
  have hSquare : L <= m ^ 2 := by nlinarith
  calc
    L ^ B <= (m ^ 2) ^ B := Real.rpow_le_rpow hLNonneg hSquare hB
    _ = m ^ (2 * B) := by rw [Real.rpow_mul hmNonneg, Real.rpow_two]
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem log_le_two_mul_log_of_sqrt_le {X y : Real}
    (hX : 1 <= X) (hy : Real.sqrt X <= y) :
    Real.log X <= 2 * Real.log y := by
  have hXPos : 0 < X := by linarith
  have hLog := Real.log_le_log (Real.sqrt_pos.mpr hXPos) hy
  rw [Real.log_sqrt hXPos.le] at hLog
  linarith
theorem sqrt_log_le_two_mul_sqrt_log_of_sqrt_le {X y : Real}
    (hX : 1 <= X) (hy : Real.sqrt X <= y) :
    Real.sqrt (Real.log X) <= 2 * Real.sqrt (Real.log y) := by
  have hLog := log_le_two_mul_log_of_sqrt_le hX hy
  have hLogX : 0 <= Real.log X := Real.log_nonneg hX
  have hLogY : 0 <= Real.log y := by linarith
  have hSquare := Real.sq_sqrt hLogY
  apply Real.sqrt_le_iff.mpr
  exact And.intro (by positivity) (by nlinarith)
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem mul_exp_neg_sqrt_log_le_of_sqrt_le {X y a : Real}
    (hX : 1 <= X) (hy : Real.sqrt X <= y) (hyX : y <= X) (ha : 0 <= a) :
    y * Real.exp (-(a * Real.sqrt (Real.log y))) <=
      X * Real.exp (-((a / 2) * Real.sqrt (Real.log X))) := by
  have hRoot := sqrt_log_le_two_mul_sqrt_log_of_sqrt_le hX hy
  have hRate := mul_le_mul_of_nonneg_left hRoot ha
  have hDecay : Real.exp (-(a * Real.sqrt (Real.log y))) <=
      Real.exp (-((a / 2) * Real.sqrt (Real.log X))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hXNonneg : 0 <= X := by linarith
  calc
    y * Real.exp (-(a * Real.sqrt (Real.log y))) <=
        X * Real.exp (-(a * Real.sqrt (Real.log y))) :=
      mul_le_mul_of_nonneg_right hyX (Real.exp_pos _).le
    _ <= X * Real.exp (-((a / 2) * Real.sqrt (Real.log X))) :=
      mul_le_mul_of_nonneg_left hDecay hXNonneg
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
variable [h2EndpointInstance : BombieriVinogradov.SiegelWalfisz.SiegelWalfiszEvidence]
include h2EndpointInstance
theorem siegel_walfisz_large_endpoint :
    exists a : Real, And (0 < a)
      (forall B : Real, 0 < B -> exists C : Real, And (0 < C)
        (forall {N : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N),
          Ne chi 1 -> forall {X : Real}, 0 < X -> 4 <= Real.log X ->
            (N : Real) <= (Real.log X) ^ B -> forall {y : Nat},
              Real.sqrt X <= (y : Real) -> (y : Real) <= X ->
                norm (VaughanMeanValue.psiCharacterSum y N chi) <=
                  C * (X * Real.exp (-(a * Real.sqrt (Real.log X)))))) := by
  choose a ha hSW using SiegelWalfisz.siegel_walfisz
  refine Exists.intro (a / 2) (And.intro (by linarith) ?_)
  intro B hB
  have hTwiceB : 0 < 2 * B := by linarith
  choose C hC hPointwise using hSW (2 * B) hTwiceB
  refine Exists.intro C (And.intro hC ?_)
  intro N inst chi hchi X hX hLogFour hMod y hyRoot hyX
  have hSize := Real.log_le_sub_one_of_pos hX
  have hXOne : 1 <= X := by linarith
  have hyPos : 0 < (y : Real) := (Real.sqrt_pos.mpr hX).trans_le hyRoot
  have hLogCompare := RealAnalysis.log_le_two_mul_log_of_sqrt_le hXOne hyRoot
  have hYSize := Real.log_le_sub_one_of_pos hyPos
  have hYTwoReal : (2 : Real) <= (y : Real) := by linarith
  have hYTwoCast : (((2 : Nat) : Real) <= (y : Real)) := by simpa using hYTwoReal
  have hYTwo : 2 <= y := Nat.cast_le.mp hYTwoCast
  have hModY : (N : Real) <= (Real.log y) ^ (2 * B) :=
    hMod.trans (RealAnalysis.rpow_le_rpow_twice_of_le_two_mul hLogFour hLogCompare hB.le)
  have hBound : norm (VaughanMeanValue.psiCharacterSum y N chi) <=
      C * ((y : Real) * Real.exp (-(a * Real.sqrt (Real.log y)))) :=
    hPointwise chi hchi hYTwo hModY
  exact hBound.trans (mul_le_mul_of_nonneg_left
    (RealAnalysis.mul_exp_neg_sqrt_log_le_of_sqrt_le hXOne hyRoot hyX ha.le) hC.le)
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.RealAnalysis
theorem nat_mul_log_le_sqrt_mul_log {X : Real} {y : Nat}
    (hX : 1 <= X) (hy : (y : Real) <= Real.sqrt X) :
    (y : Real) * Real.log y <= Real.sqrt X * Real.log X := by
  by_cases hZero : y = 0
  case pos =>
    subst y
    simpa using mul_nonneg (Real.sqrt_nonneg X) (Real.log_nonneg hX)
  case neg =>
    have hyPos : 0 < (y : Real) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hZero)
    have hyX : (y : Real) <= X := hy.trans (Real.sqrt_le_self_iff.mpr (Or.inr hX))
    have hLog : Real.log y <= Real.log X := Real.log_le_log hyPos hyX
    calc
      (y : Real) * Real.log y <= (y : Real) * Real.log X :=
        mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg y)
      _ <= Real.sqrt X * Real.log X :=
        mul_le_mul_of_nonneg_right hy (Real.log_nonneg hX)
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sqrt_exponentialLog_scale_factorization {x t a : Real}
    (hx : 0 < x) (hSquare : t ^ 2 = Real.log x) :
    (x * Real.exp (-(a * t))) *
        Real.exp (-(1 / 2 : Real) * t ^ 2 + a * t) = Real.sqrt x := by
  have hxExp : x = Real.exp (t ^ 2) := by rw [hSquare, Real.exp_log hx]
  have hRoot : Real.exp (t ^ 2 / 2) = Real.sqrt x := by
    rw [hSquare, <- Real.log_sqrt hx.le, Real.exp_log (Real.sqrt_pos.mpr hx)]
  have hCancel : t ^ 2 + (-(a * t)) + (-(1 / 2 : Real) * t ^ 2 + a * t) =
      t ^ 2 / 2 := by ring
  calc
    (x * Real.exp (-(a * t))) * Real.exp (-(1 / 2 : Real) * t ^ 2 + a * t) =
        (Real.exp (t ^ 2) * Real.exp (-(a * t))) *
          Real.exp (-(1 / 2 : Real) * t ^ 2 + a * t) := by rw [hxExp]
    _ = Real.exp (t ^ 2 + (-(a * t)) +
        (-(1 / 2 : Real) * t ^ 2 + a * t)) := by
      rw [<- Real.exp_add, <- Real.exp_add]
    _ = Real.exp (t ^ 2 / 2) := by rw [hCancel]
    _ = Real.sqrt x := hRoot
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sqrt_mul_sq_le_exponentialLog_scale {x t a : Real}
    (hx : 0 < x) (hSquare : t ^ 2 = Real.log x) (ht : 1 <= t)
    (ha : a <= (1 / 4 : Real)) :
    Real.sqrt x * t ^ 2 <= 32 * (x * Real.exp (-(a * t))) := by
  have hQuadratic :
      t ^ 2 * Real.exp (-(1 / 2 : Real) * t ^ 2 + a * t) <= 32 := by
    have hRate : a + (1 / 4 : Real) <= (1 / 2 : Real) := by linarith
    have h := pow_mul_exp_quadratic_le_factorial_div_pow
      (r := (1 / 2 : Real)) (b := (1 / 4 : Real)) (a := a) (t := t)
      (by norm_num) (by norm_num) hRate ht 2
    convert h using 1
    norm_num
  have hFactor := sqrt_exponentialLog_scale_factorization (a := a) hx hSquare
  have hScale : 0 <= x * Real.exp (-(a * t)) := by positivity
  calc
    Real.sqrt x * t ^ 2 = ((x * Real.exp (-(a * t))) *
        Real.exp (-(1 / 2 : Real) * t ^ 2 + a * t)) * t ^ 2 := by rw [hFactor]
    _ = (x * Real.exp (-(a * t))) *
        (t ^ 2 * Real.exp (-(1 / 2 : Real) * t ^ 2 + a * t)) := by ring
    _ <= (x * Real.exp (-(a * t))) * 32 :=
      mul_le_mul_of_nonneg_left hQuadratic hScale
    _ = 32 * (x * Real.exp (-(a * t))) := by ring
theorem sqrt_mul_log_le_exponentialLog_scale {x a : Real}
    (hx : 0 < x) (hLog : 1 <= Real.log x) (ha : a <= (1 / 4 : Real)) :
    Real.sqrt x * Real.log x <=
      32 * (x * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
  have hLogNonneg : 0 <= Real.log x := by linarith
  have hSquare := Real.sq_sqrt hLogNonneg
  have h := sqrt_mul_sq_le_exponentialLog_scale (a := a) hx hSquare
    (Real.one_le_sqrt.mpr hLog) ha
  rw [hSquare] at h
  exact h
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.VaughanMeanValue
theorem norm_psiCharacterSum_le_smallEndpoint {X a : Real} {N y : Nat}
    (chi : _root_.DirichletCharacter Complex N) (hX : 1 <= X)
    (hLog : 1 <= Real.log X) (ha : a <= (1 / 4 : Real))
    (hy : (y : Real) <= Real.sqrt X) :
    norm (psiCharacterSum y N chi) <=
      32 * (X * Real.exp (-(a * Real.sqrt (Real.log X)))) := by
  have hXPos : 0 < X := by linarith
  exact (norm_psiCharacterSum_le_mul_log chi y).trans
    ((RealAnalysis.nat_mul_log_le_sqrt_mul_log hX hy).trans
      (RealAnalysis.sqrt_mul_log_le_exponentialLog_scale hXPos hLog ha))
end BombieriVinogradov.VaughanMeanValue
end
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
variable [h2EndpointInstance : BombieriVinogradov.SiegelWalfisz.SiegelWalfiszEvidence]
include h2EndpointInstance
theorem maximal_siegel_walfisz :
    exists a : Real, And (0 < a)
      (forall B : Real, 0 < B -> exists C : Real, And (0 < C)
        (forall {N : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N),
          Ne chi 1 -> forall {X : Real}, Real.exp (4 : Real) <= X ->
            (N : Real) <= (Real.log X) ^ B ->
              VaughanMeanValue.maximalPsiNorm X chi <=
                C * (X * Real.exp (-(a * Real.sqrt (Real.log X)))))) := by
  choose a ha hUniform using siegel_walfisz_large_endpoint
  let c : Real := min a (1 / 4 : Real)
  have hcPos : 0 < c := by
    dsimp [c]
    positivity
  have hcRate : c <= a := by
    dsimp [c]
    exact min_le_left a (1 / 4 : Real)
  have hcQuarter : c <= (1 / 4 : Real) := by
    dsimp [c]
    exact min_le_right a (1 / 4 : Real)
  refine Exists.intro c (And.intro hcPos ?_)
  intro B hB
  choose C hC hLarge using hUniform B hB
  refine Exists.intro (C + 32) (And.intro (by linarith) ?_)
  intro N inst chi hchi X hX hMod
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogOne : 1 <= Real.log X := by linarith
  have hSize := Real.log_le_sub_one_of_pos hXPos
  have hXOne : 1 <= X := by linarith
  have hScale : 0 <= X * Real.exp (-(c * Real.sqrt (Real.log X))) := by positivity
  have hDecay : Real.exp (-(a * Real.sqrt (Real.log X))) <=
      Real.exp (-(c * Real.sqrt (Real.log X))) :=
    Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hcRate (Real.sqrt_nonneg _)))
  unfold VaughanMeanValue.maximalPsiNorm
  apply Finset.sup'_le
  intro y hy
  have hyFloor : y <= Nat.floor X := Nat.le_of_lt_succ (Finset.mem_range.mp hy)
  have hyX : (y : Real) <= X := (Nat.le_floor_iff hXPos.le).mp hyFloor
  by_cases hSmall : (y : Real) <= Real.sqrt X
  case pos =>
    exact (VaughanMeanValue.norm_psiCharacterSum_le_smallEndpoint
      chi hXOne hLogOne hcQuarter hSmall).trans
        (mul_le_mul_of_nonneg_right (show (32 : Real) <= C + 32 by linarith) hScale)
  case neg =>
    have hBound := hLarge chi hchi (X := X) hXPos hLogFour hMod
      (y := y) (lt_of_not_ge hSmall).le hyX
    calc
      norm (VaughanMeanValue.psiCharacterSum y N chi) <=
          C * (X * Real.exp (-(a * Real.sqrt (Real.log X)))) := hBound
      _ <= C * (X * Real.exp (-(c * Real.sqrt (Real.log X)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hDecay hXPos.le) hC.le
      _ <= (C + 32) * (X * Real.exp (-(c * Real.sqrt (Real.log X)))) :=
        mul_le_mul_of_nonneg_right (show C <= C + 32 by linarith) hScale
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem card_nonprincipal_add_one_eq_totient {N : Nat} [NeZero N] :
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 = N.totient := by
  have hCard := Finset.card_erase_add_one
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [Finset.card_univ, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard
end BombieriVinogradov.DirichletCharacter
end
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem card_primitive_nonprincipal_le_totient {N : Nat} [NeZero N] :
    ((LargeSieve.primitiveCharacters N).erase 1).card <= N.totient := by
  calc
    ((LargeSieve.primitiveCharacters N).erase 1).card <=
        (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card :=
      Finset.card_le_card (Finset.erase_subset_erase 1
        (Finset.subset_univ (LargeSieve.primitiveCharacters N)))
    _ <= (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 :=
      Nat.le_succ _
    _ = N.totient := card_nonprincipal_add_one_eq_totient
end BombieriVinogradov.DirichletCharacter
end
section
universe u
namespace BombieriVinogradov.RealAnalysis
theorem sum_div_le_of_card_le {I : Type u} (s : Finset I) (f : I -> Real)
    {t K : Real} (ht : 0 < t) (hCard : (s.card : Real) <= t)
    (hK : 0 <= K) (hf : forall i, (s : Set I) i -> f i <= K) :
    Finset.sum s f / t <= K := by
  have hSum : Finset.sum s f <= t * K := by
    calc
      Finset.sum s f <= Finset.sum s (fun _ => K) :=
        Finset.sum_le_sum (fun i hi => hf i hi)
      _ = (s.card : Real) * K := by rw [Finset.sum_const, nsmul_eq_mul]
      _ <= t * K := mul_le_mul_of_nonneg_right hCard hK
  calc
    Finset.sum s f / t <= t * K / t := div_le_div_of_nonneg_right hSum ht.le
    _ = K := by field_simp
end BombieriVinogradov.RealAnalysis
end
section
open scoped Classical
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem nonprincipalPrimitiveMaximalSum_div_totient_le
    {X K : Real} {N : Nat} [NeZero N] (hK : 0 <= K)
    (hBound : forall chi : _root_.DirichletCharacter Complex N,
      Ne chi 1 -> VaughanMeanValue.maximalPsiNorm X chi <= K) :
    nonprincipalPrimitiveMaximalSum X N / (N.totient : Real) <= K := by
  have hPhi : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hCard : ((((LargeSieve.primitiveCharacters N).erase 1).card : Nat) : Real) <=
      (N.totient : Real) :=
    Nat.cast_le.mpr (DirichletCharacter.card_primitive_nonprincipal_le_totient (N := N))
  have hErase :
      @Finset.erase (DirichletCharacter ℂ N) (fun a b => Classical.propDecidable (a = b))
          (LargeSieve.primitiveCharacters N) 1 =
        @Finset.erase (DirichletCharacter ℂ N) (fun a b => FunLike.toDecidableEq a b)
          (LargeSieve.primitiveCharacters N) 1 := by
    apply Finset.ext
    intro chi
    simp only [Finset.mem_erase]
  unfold nonprincipalPrimitiveMaximalSum
  apply (congrArg (fun S : Finset (DirichletCharacter ℂ N) =>
    Finset.sum S (fun chi => VaughanMeanValue.maximalPsiNorm X chi) / (N.totient : ℝ) ≤ K) hErase).mpr
  exact RealAnalysis.sum_div_le_of_card_le
    ((LargeSieve.primitiveCharacters N).erase 1)
    (fun chi => VaughanMeanValue.maximalPsiNorm X chi)
    (t := (N.totient : Real)) (K := K) hPhi hCard hK
    (fun chi hchi => hBound chi (Finset.ne_of_mem_erase hchi))
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.RealAnalysis
theorem rpow_mul_rpow_le_div_of_saving {X L b t delta w p : Real}
    (hX : 1 <= X) (hL : 1 <= L) (hLog : L ^ b <= X ^ delta)
    (hDegree : w + p <= b) (hGap : t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w := by
  have hXPos : 0 < X := zero_lt_one.trans_le hX
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hLPos w
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hLogDegree : L ^ (w + p) <= X ^ delta :=
    (Real.rpow_le_rpow_of_exponent_le hL hDegree).trans hLog
  have hProduct : (X ^ t * L ^ p) * L ^ w <= X := by
    calc
      (X ^ t * L ^ p) * L ^ w = X ^ t * L ^ (w + p) := by
        rw [Real.rpow_add hLPos w p]
        ring
      _ <= X ^ t * X ^ delta :=
        mul_le_mul_of_nonneg_left hLogDegree (Real.rpow_nonneg hXPos.le t)
      _ = X ^ (t + delta) := (Real.rpow_add hXPos t delta).symm
      _ <= X ^ (1 : Real) := Real.rpow_le_rpow_of_exponent_le hX hGap
      _ = X := Real.rpow_one X
  calc
    X ^ t * L ^ p = (X ^ t * L ^ p) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem psiGlobal_zero : psiGlobal 0 = 0 := by
  simp [psiGlobal]
theorem psiProgression_zero (N : Nat) (a : ZMod N) : psiProgression 0 N a = 0 := by
  simp [psiProgression]
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.RealAnalysis
theorem log_mul_log_nat_le_of_le_floor {N y : Nat} {X : Real}
    (hX : 0 <= X) (hy : 0 < y) (hyX : y <= Nat.floor X) :
    Real.log N * Real.log y / Real.log (2 : Real) <=
      Real.log N * Real.log X / Real.log (2 : Real) := by
  have hLog := Real.log_le_log (Nat.cast_pos.mpr hy)
    ((Nat.cast_le.mpr hyX).trans (Nat.floor_le hX))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLog (Real.log_natCast_nonneg N))
    (Real.log_pos (by norm_num : (1 : Real) < 2)).le
theorem log_mul_log_div_log_two_nonneg (N : Nat) {X : Real} (hX : 1 <= X) :
    0 <= Real.log N * Real.log X / Real.log (2 : Real) :=
  div_nonneg (mul_nonneg (Real.log_natCast_nonneg N) (Real.log_nonneg hX))
    (Real.log_pos (by norm_num : (1 : Real) < 2)).le
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem primitive_sigma_eq_of_lift_eq {d e N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (he : Dvd.dvd e N)
    (chi : _root_.DirichletCharacter Complex d) (psi : _root_.DirichletCharacter Complex e)
    (hchi : chi.IsPrimitive) (hpsi : psi.IsPrimitive)
    (h : _root_.DirichletCharacter.changeLevel hd chi =
      _root_.DirichletCharacter.changeLevel he psi) :
    (Sigma.mk d chi : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) =
      Sigma.mk e psi := by
  have hConductor := congrArg
    (fun eta : _root_.DirichletCharacter Complex N => eta.conductor) h
  rw [_root_.DirichletCharacter.conductor_changeLevel,
    _root_.DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(_root_.DirichletCharacter.isPrimitive_def chi).mp hchi,
    (_root_.DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar := _root_.DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl
theorem primitiveCharacter_sigma_changeLevel_eq {d N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (chi : _root_.DirichletCharacter Complex d)
    (hchi : chi.IsPrimitive) :
    (Sigma.mk (_root_.DirichletCharacter.changeLevel hd chi).conductor
      (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter :
        Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) = Sigma.mk d chi := by
  exact primitive_sigma_eq_of_lift_eq
    (_root_.DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (_root_.DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter
end BombieriVinogradov.DirichletCharacter
end
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem sum_nonprincipal_eq_sum_primitive_conductors {N : Nat} [NeZero N]
    (F : (q : Nat) -> _root_.DirichletCharacter Complex q -> Real) :
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => F chi.conductor chi.primitiveCharacter) =
    Finset.sum N.divisors (fun q =>
      Finset.sum ((LargeSieve.primitiveCharacters q).erase 1) (F q)) := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p hp => _root_.DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2)
    ?mem ?inj ?surj ?weight
  case mem =>
    intro p hp
    have hChar := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
    apply Finset.mem_erase.mpr
    exact And.intro
      (fun h => hChar ((_root_.DirichletCharacter.changeLevel_eq_one_iff _).mp h))
      (Finset.mem_univ _)
  case inj =>
    intro p hp q hq h
    exact primitive_sigma_eq_of_lift_eq _ _ p.2 q.2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2).2 h
  case surj =>
    intro chi hchi
    exact Exists.intro (Sigma.mk chi.conductor chi.primitiveCharacter)
      (Exists.intro (Finset.mem_sigma.mpr (And.intro
        (Nat.mem_divisors.mpr (And.intro chi.conductor_dvd_level (NeZero.ne N)))
        (Finset.mem_erase.mpr (And.intro
          (primitiveCharacter_ne_one_of_ne_one chi (Finset.mem_erase.mp hchi).1)
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            chi.primitiveCharacter_isPrimitive)))))) chi.changeLevel_primitiveCharacter)
  case weight =>
    intro p hp
    exact (congrArg (fun z : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q) =>
      F z.1 z.2) (primitiveCharacter_sigma_changeLevel_eq
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2)).symm
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.VaughanMeanValue
theorem norm_psiCharacterSum_le_primitive_add_log_mul_log
    {N x : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N) (hx : 0 < x) :
    norm (psiCharacterSum x N chi) <=
      norm (psiCharacterSum x chi.conductor chi.primitiveCharacter) +
        Real.log N * Real.log x / Real.log (2 : Real) := by
  exact (norm_le_norm_add_norm_sub' (psiCharacterSum x N chi)
    (psiCharacterSum x chi.conductor chi.primitiveCharacter)).trans
    (add_le_add (le_refl _) ((norm_psiCharacterSum_sub_primitive_le_mangoldt chi x).trans
      (nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx)))
end BombieriVinogradov.VaughanMeanValue
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_div_add_error_div_le_sum_div_add_error
    {I : Type} (s : Finset I) (f g : I -> Real) {B t : Real}
    (ht : 0 < t) (hCard : (s.card : Real) + 1 = t)
    (hfg : forall i : I, (s : Set I) i -> f i <= g i + B) :
    Finset.sum s f / t + B / t <= Finset.sum s g / t + B := by
  have hSum := Finset.sum_le_sum hfg
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hSum
  have hDiv := div_le_div_of_nonneg_right hSum ht.le
  have hCancel : t * B / t = B := by field_simp
  calc
    Finset.sum s f / t + B / t <=
        (Finset.sum s g + (s.card : Real) * B) / t + B / t :=
      add_le_add hDiv (le_refl _)
    _ = Finset.sum s g / t + ((s.card : Real) + 1) * B / t := by ring
    _ = Finset.sum s g / t + B := by rw [hCard, hCancel]
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem ofReal_psiGlobal (x : Nat) :
    (psiGlobal x : Complex) =
      Finset.sum (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) := by
  rw [psiGlobal, Complex.ofReal_sum]
theorem ofReal_psiProgression (x N : Nat) (a : ZMod N) :
    (psiProgression x N a : Complex) =
      Finset.sum (Finset.Icc 1 x) (fun n =>
        if a = (n : ZMod N) then (ArithmeticFunction.vonMangoldt n : Complex) else 0) := by
  rw [psiProgression, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _hn
  by_cases h : a = (n : ZMod N)
  case pos => simp only [if_pos h]
  case neg => simp only [if_neg h, Complex.ofReal_zero]
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem sum_characters_weighted_eq_totient_mul_residue
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
      chi (Inv.inv (a : ZMod N)) *
        Finset.sum s (fun n => f n * chi (n : ZMod N))) =
      (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _hn
  calc
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
        chi (Inv.inv (a : ZMod N)) * (f n * chi (n : ZMod N))) =
        f n * Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
          chi (Inv.inv (a : ZMod N)) * chi (n : ZMod N)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro chi _hchi
      ring
    _ = f n * (if (a : ZMod N) = (n : ZMod N) then (N.totient : Complex) else 0) := by
      rw [_root_.DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex) a.isUnit]
    _ = (N.totient : Complex) *
        (if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
      by_cases h : (a : ZMod N) = (n : ZMod N)
      case pos => rw [if_pos h, if_pos h]; ring
      case neg => rw [if_neg h, if_neg h]; ring
end BombieriVinogradov.DirichletCharacter
end
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem totient_mul_residue_eq_nonprincipal_add_principal
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) =
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) +
        Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) := by
  have hOne : (1 : _root_.DirichletCharacter Complex N)
      (Inv.inv (a : ZMod N)) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe (Inv.inv a)
  have hSplit := Finset.sum_erase_add
    (Finset.univ : Finset (_root_.DirichletCharacter Complex N))
    (fun chi => chi (Inv.inv (a : ZMod N)) *
      Finset.sum s (fun n => f n * chi (n : ZMod N)))
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [hOne, one_mul, sum_characters_weighted_eq_totient_mul_residue] at hSplit
  exact hSplit.symm
end BombieriVinogradov.DirichletCharacter
end
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem norm_totient_mul_residue_sub_sum_le
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
      norm (Finset.sum s f - Finset.sum s (fun n => f n *
        (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := by
  have hRest :
      norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro chi _hchi
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (chi.norm_le_one (Inv.inv (a : ZMod N)))
  calc
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) =
      norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) -
        (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)))) := by
      rw [totient_mul_residue_eq_nonprincipal_add_principal]
      congr 1
      ring
    _ <= norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := norm_sub_le _ _
    _ <= Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) :=
      add_le_add hRest (le_refl _)
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem principal_natCast_eq_indicator (N n : Nat) :
    (1 : _root_.DirichletCharacter Complex N) (n : ZMod N) =
      if Nat.Coprime n N then 1 else 0 := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1 : _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem sum_sub_principal_eq_sum_filter (N : Nat)
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum s f - Finset.sum s (fun n =>
      f n * (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) =
      Finset.sum (s.filter (fun n => Not (Nat.Coprime n N))) f := by
  rw [<- Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [principal_natCast_eq_indicator]
  by_cases h : Nat.Coprime n N
  case pos =>
    have hNot : Not (Not (Nat.Coprime n N)) := fun hBad => hBad h
    rw [if_pos h, if_neg hNot, mul_one, sub_self]
  case neg =>
    rw [if_neg h, if_pos h, mul_zero, sub_zero]
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem norm_psiGlobal_sub_principal_le_log_mul_log
    {N x : Nat} [NeZero N] (hx : 0 < x) :
    norm ((WeightedBombieriVinogradov.psiGlobal x : Complex) -
      VaughanMeanValue.psiCharacterSum x N (1 : _root_.DirichletCharacter Complex N)) <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  rw [WeightedBombieriVinogradov.ofReal_psiGlobal, VaughanMeanValue.psiCharacterSum,
    sum_sub_principal_eq_sum_filter, <- Complex.ofReal_sum]
  rw [Complex.norm_of_nonneg
    (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
  exact nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.RealAnalysis
theorem abs_sub_div_le_of_abs_mul_sub_le {t p q B : Real}
    (ht : 0 < t) (h : abs (t * p - q) <= B) :
    abs (p - q / t) <= B / t := by
  have hId : t * (p - q / t) = t * p - q := by field_simp
  have hQuotient : t * (B / t) = B := by field_simp
  have hAbs : abs (t * p - q) = t * abs (p - q / t) := by
    rw [<- hId, abs_mul, abs_of_pos ht]
  have hScaled : t * abs (p - q / t) <= t * (B / t) := by
    rw [<- hAbs, hQuotient]
    exact h
  exact le_of_mul_le_mul_left hScaled ht
end BombieriVinogradov.RealAnalysis
end
section
open scoped Classical
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem abs_psiProgression_sub_psiGlobal_div_totient_le
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) / (N.totient : Real) +
      Real.log N * Real.log x / ((N.totient : Real) * Real.log (2 : Real)) := by
  have hFinite := DirichletCharacter.norm_totient_mul_residue_sub_sum_le a
    (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex))
  rw [<- ofReal_psiProgression, <- ofReal_psiGlobal] at hFinite
  change norm ((N.totient : Complex) * (psiProgression x N (a : ZMod N) : Complex) -
      (psiGlobal x : Complex)) <=
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) +
    norm ((psiGlobal x : Complex) - VaughanMeanValue.psiCharacterSum x N
      (1 : _root_.DirichletCharacter Complex N)) at hFinite
  have hBound := hFinite.trans (add_le_add (le_refl _)
    (DirichletCharacter.norm_psiGlobal_sub_principal_le_log_mul_log hx))
  rw [<- Complex.ofReal_natCast N.totient, <- Complex.ofReal_mul,
    <- Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hBound
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hNormalized := RealAnalysis.abs_sub_div_le_of_abs_mul_sub_le hTotient hBound
  simpa only [add_div, div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)]
    using hNormalized
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
open scoped Classical
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem abs_psiProgression_sub_psiGlobal_div_totient_le_primitive
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => norm (VaughanMeanValue.psiCharacterSum x d chi))) / (N.totient : Real) +
      Real.log N * Real.log x / Real.log (2 : Real) := by
  have hCard :
      ((Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card : Real) + 1 =
        (N.totient : Real) := by
    have hCast := congrArg (fun m : Nat => (m : Real))
      (DirichletCharacter.card_nonprincipal_add_one_eq_totient (N := N))
    simpa only [Nat.cast_add, Nat.cast_one] using hCast
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hAverage := RealAnalysis.sum_div_add_error_div_le_sum_div_add_error
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x chi.conductor chi.primitiveCharacter))
    hTotient hCard
    (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_primitive_add_log_mul_log chi hx)
  simp only [div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)] at hAverage
  have hCombined := (abs_psiProgression_sub_psiGlobal_div_totient_le a hx).trans hAverage
  rw [DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors (N := N)
    (fun d chi => norm (VaughanMeanValue.psiCharacterSum x d chi))] at hCombined
  exact hCombined
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
open scoped Classical
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
    {X : Real} {N y : Nat} [NeZero N] (a : Units (ZMod N))
    (hX : 2 <= X) (hy : y <= Nat.floor X) :
    abs (psiProgression y N (a : ZMod N) - psiGlobal y / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => VaughanMeanValue.maximalPsiNorm X chi)) / (N.totient : Real) +
      Real.log N * Real.log X / Real.log (2 : Real) := by
  have hX0 : 0 <= X := by linarith
  have hX1 : 1 <= X := by linarith
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  by_cases hZero : y = 0
  case pos =>
    subst y
    rw [psiProgression_zero, psiGlobal_zero, zero_div, sub_zero, abs_zero]
    exact add_nonneg (div_nonneg
      (Finset.sum_nonneg (fun d _ => Finset.sum_nonneg
        (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi))) hTotient.le)
      (RealAnalysis.log_mul_log_div_log_two_nonneg N hX1)
  case neg =>
    apply (abs_psiProgression_sub_psiGlobal_div_totient_le_primitive a
      (Nat.pos_of_ne_zero hZero)).trans
    exact add_le_add (div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun d _ => Finset.sum_le_sum
        (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_maximalPsiNorm chi hy)))
      hTotient.le) (RealAnalysis.log_mul_log_nat_le_of_le_floor hX0
        (Nat.pos_of_ne_zero hZero) hy)
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem maximalWeightedDiscrepancy_le_primitive
    {X : Real} {N : Nat} [NeZero N] (hX : 2 <= X) :
    maximalWeightedDiscrepancy X N <=
      Finset.sum N.divisors (nonprincipalPrimitiveMaximalSum X) / (N.totient : Real) +
        Real.log N * Real.log X / Real.log (2 : Real) := by
  unfold maximalWeightedDiscrepancy
  exact ciSup_le (fun a => ciSup_le (fun y =>
    abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
      a hX (Nat.le_of_lt_succ y.isLt)))
end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.RealAnalysis
theorem eventually_log_rpow_le_rpow (b : Real) {delta : Real} (hDelta : 0 < delta) :
    Filter.Eventually (fun X : Real => (Real.log X) ^ b <= X ^ delta) Filter.atTop := by
  have hBound := (_root_.isLittleO_log_rpow_rpow_atTop b hDelta).def
    (show (0 : Real) < 1 from zero_lt_one)
  refine (hBound.and (Filter.eventually_ge_atTop (1 : Real))).mono ?_
  intro X h
  have hX : 0 <= X := zero_le_one.trans h.2
  have hLog : 0 <= (Real.log X) ^ b := Real.rpow_nonneg (Real.log_nonneg h.2) b
  have hPower : 0 <= X ^ delta := Real.rpow_nonneg hX delta
  simpa only [Real.norm_of_nonneg hLog, Real.norm_of_nonneg hPower, one_mul] using h.1
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem floor_rpow_le_self {X theta : Real} (hX : 1 <= X) (hTheta : theta <= 1) :
    (Nat.floor (X ^ theta) : Real) <= X := by
  calc
    (Nat.floor (X ^ theta) : Real) <= X ^ theta :=
      Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hX) theta)
    _ <= X ^ (1 : Real) := Real.rpow_le_rpow_of_exponent_le hX hTheta
    _ = X := Real.rpow_one X
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sqrt_rpow_twice {t : Real} (ht : 0 <= t) (b : Real) :
    (Real.sqrt t) ^ (2 * b) = t ^ b := by
  rw [Real.rpow_mul (Real.sqrt_nonneg t), Real.rpow_two, Real.sq_sqrt ht]
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem eventually_log_rpow_mul_exp_sqrt_le_one (b : Real) {a : Real} (ha : 0 < a) :
    Filter.Eventually
      (fun X : Real => (Real.log X) ^ b * Real.exp (-(a * Real.sqrt (Real.log X))) <= 1)
      Filter.atTop := by
  have hLimit := (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * b) a ha).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hSmall := (tendsto_order.mp hLimit).2 (1 : Real) zero_lt_one
  refine (hSmall.and (Filter.eventually_ge_atTop (1 : Real))).mono ?_
  intro X h
  have hBound : (Real.sqrt (Real.log X)) ^ (2 * b) *
      Real.exp (-a * Real.sqrt (Real.log X)) < 1 := h.1
  rw [sqrt_rpow_twice (Real.log_nonneg h.2) b, neg_mul] at hBound
  exact hBound.le
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem bounded_log_rescaling {X T A K : Real}
    (hX : 3 <= X) (hXT : X <= T) (hA : 1 <= A) (hK : 0 <= K) :
    K <= ((K + 1) * (Real.log T) ^ A) *
      (X / (Real.log X) ^ A) := by
  have hXPos : 0 < X := by linarith
  have hTPos : 0 < T := hXPos.trans_le hXT
  have hXOne : 1 <= X := by linarith
  have hLogXOne : 1 <= Real.log X := by
    have hLogThree : 1 <= Real.log (3 : Real) := by
      rw [Real.le_log_iff_exp_le (by linarith : (0 : Real) < 3)]
      exact Real.exp_one_lt_three.le
    exact hLogThree.trans (Real.log_le_log (by linarith) hX)
  have hLogOrder : Real.log X <= Real.log T :=
    Real.log_le_log hXPos hXT
  have hPower : (Real.log X) ^ A <= (Real.log T) ^ A :=
    Real.rpow_le_rpow (by linarith) hLogOrder (by linarith)
  have hPowerPos : 0 < (Real.log X) ^ A :=
    Real.rpow_pos_of_pos (by linarith) A
  have hProduct :
      (Real.log X) ^ A <= (Real.log T) ^ A * X := by
    calc
      (Real.log X) ^ A = (Real.log X) ^ A * 1 := by ring
      _ <= (Real.log T) ^ A * X :=
        mul_le_mul hPower hXOne (by linarith)
          (Real.rpow_nonneg (by linarith) A)
  have hScale :
      1 <= (Real.log T) ^ A * (X / (Real.log X) ^ A) := by
    apply le_of_mul_le_mul_right
    case a0 => exact hPowerPos
    case bc =>
      calc
        1 * (Real.log X) ^ A = (Real.log X) ^ A := by ring
        _ <= (Real.log T) ^ A * X := hProduct
        _ = ((Real.log T) ^ A * (X / (Real.log X) ^ A)) *
            (Real.log X) ^ A := by field_simp
  calc
    K <= K + 1 := by linarith
    _ = (K + 1) * 1 := by ring
    _ <= (K + 1) *
        ((Real.log T) ^ A * (X / (Real.log X) ^ A)) :=
      mul_le_mul_of_nonneg_left hScale (by linarith)
    _ = ((K + 1) * (Real.log T) ^ A) *
        (X / (Real.log X) ^ A) := by ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem eventually_primePowerMeanError
    (theta : Real) (hTheta : theta < 1 / 2) (A : Real) :
    Filter.Eventually (fun X : Real =>
      (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
        4 * (X / (Real.log X) ^ A)) Filter.atTop := by
  let delta : Real := 1 / 2 - theta
  have hDelta : 0 < delta := by
    dsimp [delta]
    linarith
  have hSaving :=
    RealAnalysis.eventually_log_rpow_le_rpow (A + 1) hDelta
  have hLarge := Filter.eventually_ge_atTop (Real.exp (4 : Real))
  refine (hSaving.and hLarge).mono ?_
  intro X h
  have hX : Real.exp (4 : Real) <= X := h.2
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hXOne : 1 <= X :=
    (Real.one_le_exp (show (0 : Real) <= 4 by positivity)).trans hX
  have hLogFour : 4 <= Real.log X :=
    (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogOne : 1 <= Real.log X := by linarith
  have hCutoff : (Nat.floor (X ^ theta) : Real) <= X ^ theta :=
    Nat.floor_le (Real.rpow_nonneg hXPos.le theta)
  have hTransfer :
      X ^ (theta + 1 / 2) * (Real.log X) ^ (1 : Real) <=
        X / (Real.log X) ^ A :=
    RealAnalysis.rpow_mul_rpow_le_div_of_saving hXOne hLogOne h.1
      (by linarith) (by dsimp [delta]; linarith)
  calc
    (Nat.floor (X ^ theta) : Real) *
        (4 * Real.sqrt X * Real.log X) <=
      X ^ theta * (4 * Real.sqrt X * Real.log X) :=
        mul_le_mul_of_nonneg_right hCutoff (by positivity)
    _ = 4 * (X ^ (theta + 1 / 2) * (Real.log X) ^ (1 : Real)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hXPos theta (1 / 2),
        Real.rpow_one]
      ring
    _ <= 4 * (X / (Real.log X) ^ A) :=
      mul_le_mul_of_nonneg_left hTransfer (by positivity)
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primePowerMeanError_global
    (theta : Real) (hTheta : theta < 1 / 2)
    (A : Real) (hA : 1 <= A) :
    exists C : Real, And (0 < C) (forall {X : Real}, 3 <= X ->
      (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
        C * (X / (Real.log X) ^ A)) := by
  have hEventually := eventually_primePowerMeanError theta hTheta A
  choose M hTail using Filter.eventually_atTop.mp hEventually
  let T : Real := max 3 M
  let K : Real := T * (4 * Real.sqrt T * Real.log T)
  let Cb : Real := (K + 1) * (Real.log T) ^ A
  have hMT : M <= T := le_max_right 3 M
  have hThreeT : 3 <= T := le_max_left 3 M
  have hTPos : 0 < T := by linarith
  have hLogTPos : 0 < Real.log T := Real.log_pos (by linarith)
  have hK : 0 <= K := by
    dsimp [K]
    positivity
  have hCb : 0 < Cb := by
    dsimp [Cb]
    positivity
  refine Exists.intro (4 + Cb) (And.intro (by positivity) ?_)
  intro X hX
  have hXPos : 0 < X := by linarith
  have hXOne : 1 <= X := by linarith
  have hLogXPos : 0 < Real.log X := Real.log_pos (by linarith)
  have hScaleNonneg : 0 <= X / (Real.log X) ^ A :=
    div_nonneg hXPos.le (Real.rpow_nonneg hLogXPos.le A)
  by_cases hLarge : T <= X
  case pos =>
    have hEvent := hTail X (hMT.trans hLarge)
    calc
      (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
        4 * (X / (Real.log X) ^ A) := hEvent
      _ <= (4 + Cb) * (X / (Real.log X) ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hScaleNonneg
  case neg =>
    have hXT : X <= T := (lt_of_not_ge hLarge).le
    have hThetaOne : theta <= 1 := by linarith
    have hCutoffX : (Nat.floor (X ^ theta) : Real) <= X :=
      RealAnalysis.floor_rpow_le_self hXOne hThetaOne
    have hCutoffT : (Nat.floor (X ^ theta) : Real) <= T :=
      hCutoffX.trans hXT
    have hLogOrder : Real.log X <= Real.log T :=
      Real.log_le_log hXPos hXT
    have hFourSqrt : 4 * Real.sqrt X <= 4 * Real.sqrt T :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXT) (by positivity)
    have hInner : 4 * Real.sqrt X * Real.log X <=
        4 * Real.sqrt T * Real.log T :=
      mul_le_mul hFourSqrt hLogOrder (Real.log_nonneg hXOne) (by positivity)
    have hBound : (Nat.floor (X ^ theta) : Real) *
        (4 * Real.sqrt X * Real.log X) <= K := by
      dsimp [K]
      exact mul_le_mul hCutoffT hInner (by positivity) (by linarith)
    have hRescale : K <= Cb * (X / (Real.log X) ^ A) := by
      simpa only [Cb] using
        (RealAnalysis.bounded_log_rescaling hX hXT hA hK)
    calc
      (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
        Cb * (X / (Real.log X) ^ A) := hBound.trans hRescale
      _ <= (4 + Cb) * (X / (Real.log X) ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hScaleNonneg
end BombieriVinogradov.PrimeCountingConversion
end

noncomputable section
open Finset Filter Real
open _root_.Real
open scoped BigOperators Classical Topology

namespace TwinH2.PrimeConditions
open BombieriVinogradov BombieriVinogradov.PrimeCountingConversion
open BombieriVinogradov.WeightedBombieriVinogradov

private theorem discrepancy_trivial {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q)
    (r : (ZMod q)ˣ) : primeDiscrepancy x q r ≤ x/q+1+2*x/sqrt q := by
  have ha := primeCountingZMod_le hx hq (r : ZMod q)
  have hb := primeCounting_le hx
  have hφ := mul_le_mul_of_nonneg_left (reciprocal_totient_le_two_div_sqrt hq) hx
  change |(Real.primeCountingZMod x q r : ℝ) - primeCounting x / q.totient| ≤ _
  calc
    _ ≤ (Real.primeCountingZMod x q r : ℝ) + primeCounting x / q.totient := by
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by
          unfold primeCounting _root_.H2AnalyticResidueTransfer.pi
          positivity)])
    _ ≤ x/q+1+x/q.totient := add_le_add ha (div_le_div_of_nonneg_right hb (by positivity))
    _ ≤ _ := add_le_add le_rfl (by convert hφ using 1 <;> ring)

section
variable [h2EndpointInstance : BombieriVinogradov.SiegelWalfisz.SiegelWalfiszEvidence]
include h2EndpointInstance

theorem prime_residue_endpoint {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 0 < q → (q:ℝ) ≤ x^(1/3:ℝ) →
      ∀ r : (ZMod q)ˣ, primeDiscrepancy x q r ≤ C*x/(log x)^A := by
  let B := 2*A
  obtain ⟨a,ha,hSW⟩ := maximal_siegel_walfisz
  obtain ⟨C,hC,hSW⟩ := hSW B (by dsimp [B]; linarith)
  obtain ⟨K,hK,hPrimePower⟩ := primePowerMeanError_global 0 (by norm_num) A hA
  let D := (C+1/log (2:ℝ)+K)/log (2:ℝ)
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp
    ((BombieriVinogradov.RealAnalysis.eventually_log_rpow_mul_exp_sqrt_le_one (A+B) ha).and
      ((log_rpow_le_rpow_eventually (A+2) (by norm_num : (0:ℝ)<1)).and
        (eventually_ge_atTop (exp (4:ℝ)))))
  let T := max 3 T₀
  have hT3 : (3:ℝ) ≤ T := le_max_left _ _
  have hT0 : 0 < T := by linarith
  have hLogT : 0 < log T := log_pos (by linarith)
  have hLog2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D+4+4*(log T)^A, by positivity, ?_⟩
  intro x hx q hq hqmax r
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hxlog : 0 < log x := log_pos (by linarith)
  let L := (log x)^A
  have hL : 0 < L := rpow_pos_of_pos hxlog _
  by_cases hbig : T ≤ x
  · obtain ⟨hDecay,hPowers,hExp⟩ := hT₀ x ((le_max_right 3 T₀).trans hbig)
    have hlog1 : 1 ≤ log x := by
      have hh := (le_log_iff_exp_le hx0).mpr hExp
      linarith
    rw [rpow_one] at hPowers
    have hlogSq : (log x)^2*L ≤ x := by
      dsimp [L]
      rw [← Real.rpow_natCast, ← Real.rpow_add hxlog, show ((2:ℕ):ℝ)+A=A+2 by norm_num <;> ring]
      exact hPowers
    have hLx : L ≤ x := (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hlog1) hL.le :
        L ≤ (log x)^2*L).trans hlogSq
    by_cases hsmall : (q:ℝ) ≤ (log x)^B
    · have hqX : (q:ℝ) ≤ x := hqmax.trans (by
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx1 (show (1/3:ℝ) ≤ 1 by norm_num))
      let M := C*(x*exp (-(a*sqrt (log x))))
      have hM : 0 ≤ M := by dsimp [M]; positivity
      have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
      have hsum : (∑ d ∈ q.divisors, nonprincipalPrimitiveMaximalSum x d) ≤ q*M := by
        calc
          _ ≤ ∑ d ∈ q.divisors, (d.totient:ℝ)*M := by
            apply sum_le_sum
            intro d hd
            have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
            letI : NeZero d := ⟨hd0.ne'⟩
            have hdq : (d:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)
            have hdφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd0
            have hh := nonprincipalPrimitiveMaximalSum_div_totient_le hM
              (fun χ hχ => hSW χ hχ hExp (hdq.trans hsmall))
            exact ((div_le_iff₀ hdφ).mp hh).trans_eq (mul_comm _ _)
          _ = q*M := by rw [←sum_mul, ←Nat.cast_sum, Nat.sum_totient]
      have hmDiv : (∑ d ∈ q.divisors, nonprincipalPrimitiveMaximalSum x d)/q.totient ≤ q*M :=
        (div_le_div_of_nonneg_right hsum (by positivity)).trans (div_le_self (by positivity) hφ)
      have hDec : (log x)^B*exp (-(a*sqrt (log x))) ≤ L⁻¹ := by
        rw [inv_eq_one_div]
        apply (le_div_iff₀ hL).2
        calc
          _ = (log x)^(A+B)*exp (-(a*sqrt (log x))) := by
            dsimp [L]
            rw [Real.rpow_add hxlog]
            ring
          _ ≤ 1 := hDecay
      have hmBudget : (q:ℝ)*M ≤ C*(x/L) := by
        calc
          _ ≤ (log x)^B*M := mul_le_mul_of_nonneg_right hsmall hM
          _ = (C*x)*((log x)^B*exp (-(a*sqrt (log x)))) := by dsimp [M]; ring
          _ ≤ (C*x)*L⁻¹ := mul_le_mul_of_nonneg_left hDec (by positivity)
          _ = C*(x/L) := by ring
      have hlogq := log_le_log hq0 hqX
      have hsmallError : log q * log x / log (2:ℝ) ≤ (log (2:ℝ))⁻¹*(x/L) := by
        have hSq : (log x)^2 ≤ x/L := (le_div_iff₀ hL).2 hlogSq
        have hmul := (mul_le_mul_of_nonneg_right hlogq hxlog.le).trans (by simpa [pow_two] using hSq)
        exact (div_le_div_of_nonneg_right hmul hLog2.le).trans_eq (by ring)
      have hPrime : 4*sqrt x*log x ≤ K*(x/L) := by
        simpa only [rpow_zero, Nat.floor_one, Nat.cast_one, one_mul] using hPrimePower hx
      letI : NeZero q := ⟨hq.ne'⟩
      have hWeight := maximalWeightedDiscrepancy_le_primitive (N:=q) (by linarith : 2 ≤ x)
      calc
        _ ≤ (maximalWeightedDiscrepancy x q+4*sqrt x*log x)/log (2:ℝ) := primeDiscrepancy_le r hx hq
        _ ≤ ((C*(x/L)+(log (2:ℝ))⁻¹*(x/L))+K*(x/L))/log (2:ℝ) :=
          div_le_div_of_nonneg_right (add_le_add (hWeight.trans
            (add_le_add (hmDiv.trans hmBudget) hsmallError)) hPrime) hLog2.le
        _ = D*(x/L) := by dsimp [D]; ring
        _ ≤ _ := by rw [mul_div_assoc]; gcongr; linarith [rpow_nonneg hLogT.le A]
    · have hqL : L ≤ (q:ℝ) :=
        (rpow_le_rpow_of_exponent_le hlog1 (by dsimp [B]; linarith)).trans (lt_of_not_ge hsmall).le
      have hqsqrt : L ≤ sqrt q := by
        calc
          _ = sqrt ((log x)^B) := by
            dsimp [L]
            rw [sqrt_eq_rpow, ← rpow_mul hxlog.le, show B*(1/2:ℝ)=A by dsimp [B]; ring]
          _ ≤ _ := sqrt_le_sqrt (lt_of_not_ge hsmall).le
      have hBase : x/q ≤ x/L := div_le_div_of_nonneg_left hx0.le hL hqL
      have hOne : 1 ≤ x/L := (le_div_iff₀ hL).2 (by simpa only [one_mul] using hLx)
      have hTail : 2*x/sqrt q ≤ 2*(x/L) := by
        rw [←mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity) hL hqsqrt
      calc
        _ ≤ x/q+1+2*x/sqrt q := discrepancy_trivial hx0.le hq r
        _ ≤ 4*(x/L) := by linarith
        _ ≤ _ := by rw [mul_div_assoc]; gcongr; linarith [rpow_nonneg hLogT.le A]
  · have hRoot : 1 ≤ sqrt q := by simpa only [sqrt_one] using sqrt_le_sqrt hq1
    have hb₁ : x/q ≤ x := by simpa using div_le_div_of_nonneg_left hx0.le zero_lt_one hq1
    have hb₂ : 2*x/sqrt q ≤ 2*x := by
      simpa using (div_le_div_of_nonneg_left (show 0 ≤ 2*x by positivity) zero_lt_one hRoot)
    have hLogL : L ≤ (log T)^A := Real.rpow_le_rpow (by positivity)
      (Real.log_le_log hx0 (lt_of_not_ge hbig).le) (by linarith)
    calc
      _ ≤ x/q+1+2*x/sqrt q := discrepancy_trivial hx0.le hq r
      _ ≤ 4*x := by linarith
      _ ≤ (4*(log T)^A)*x/L := (le_div_iff₀ hL).2 (by nlinarith [mul_le_mul_of_nonneg_left hLogL hx0.le])
      _ ≤ _ := by gcongr; linarith

end
end TwinH2.PrimeConditions
end


open Finset Real
open _root_.Real
open scoped BigOperators

theorem OMA.h2PrimeResidues :
  (
    let ψ {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) :=
      ∑ n ∈ Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n:ZMod q)
    ∃ a > (0:ℝ), ∀ A : ℝ, 0<A → ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q]
      (χ : DirichletCharacter ℂ q), χ≠1 → ∀ {x : ℕ}, 2≤x → (q:ℝ)≤(log x)^A →
        ‖ψ χ x‖ ≤ C*((x:ℝ)*exp (-(a*sqrt (log x))))
  ) → (
    ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ x^(1/3:ℝ) → ∀ a : (ZMod q)ˣ,
        |({p : ℕ | p.Prime ∧ (p : ZMod q) = (a : ZMod q) ∧ p ≤ x}.ncard : ℝ) -
          (Nat.primeCounting ⌊x⌋₊ : ℝ)/q.totient| ≤ C*x/(log x)^A
  ) := by
  intro estimate
  letI : BombieriVinogradov.SiegelWalfisz.SiegelWalfiszEvidence := ⟨estimate⟩
  exact fun _ hA => TwinH2.PrimeConditions.prime_residue_endpoint hA

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

end H2AnalyticResidueTransfer

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H3_R1.H4 := fun exclusion bounds =>
  H2AnalyticResidueTransfer.OMA.h2PrimeResidues (OMA.h2DistributionPrimitiveTransfer (treatZeros exclusion bounds))
