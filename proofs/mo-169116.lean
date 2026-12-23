import OMAStatements.S_mo_169116
import Mathlib.RingTheory.Valuation.LocalSubring

/-
Crux: for every finite field k, every elliptic Weierstrass curve E over
RatFunc k, every multiplicative place v of E, and every variable change C
with minimalModel v E = C • E, there exists an additive homomorphism
t : E.toAffine.Point →+ UnitAddCircle with the following properties.
For every Q : E.toAffine.Point, discOrder v E • t Q = 0.
For every Q : E.toAffine.Point, there exists a : ℝ in Set.Ico 0 1 with
t Q = (a : UnitAddCircle) and
foldedGradient v (C • E) (changePointHom E C Q) =
min (a * (discOrder v E : ℝ)) ((1 - a) * (discOrder v E : ℝ)).
The foldedGradient is zero at infinity or a pole and otherwise the lesser
of the two Weierstrass tangent partial derivative orders.
-/

namespace OMA.S_mo_169116

open scoped BigOperators
open Filter Finset

universe u

private theorem integralAt_iff {k : Type u} [Field k] (v : Place k)
    (W : WeierstrassCurve (RatFunc k)) :
    integralAt v W ↔ W.IsIntegral (placeValuation v).valuationSubring := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₆⟩
    exact WeierstrassCurve.isIntegral_of_exists_lift _
      ⟨⟨_, h₁⟩, rfl⟩ ⟨⟨_, h₂⟩, rfl⟩ ⟨⟨_, h₃⟩, rfl⟩
      ⟨⟨_, h₄⟩, rfl⟩ ⟨⟨_, h₆⟩, rfl⟩
  · intro h
    obtain ⟨W₀, rfl⟩ := h.integral
    exact ⟨W₀.a₁.property, W₀.a₂.property, W₀.a₃.property, W₀.a₄.property, W₀.a₆.property⟩

private theorem integral_discriminant_le_one {k : Type u} [Field k] {v : Place k}
    {W : WeierstrassCurve (RatFunc k)} (h : integralAt v W) :
    placeValuation v W.Δ ≤ 1 := by
  letI := (integralAt_iff v W).mp h
  obtain ⟨a, ha⟩ := W.Δ_integral_of_isIntegral (placeValuation v).valuationSubring
  rw [← ha]
  exact a.property

private theorem minimalModel_spec {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) :
    (∃ C : WeierstrassCurve.VariableChange (RatFunc k), minimalModel v E = C • E) ∧
      integralAt v (minimalModel v E) ∧
      ∀ C : WeierstrassCurve.VariableChange (RatFunc k), integralAt v (C • E) →
        placeValuation v (C • E).Δ ≤ placeValuation v (minimalModel v E).Δ := by
  classical
  let P (W : WeierstrassCurve (RatFunc k)) : Prop :=
    (∃ C : WeierstrassCurve.VariableChange (RatFunc k), W = C • E) ∧
      integralAt v W ∧ ∀ C : WeierstrassCurve.VariableChange (RatFunc k),
        integralAt v (C • E) → placeValuation v (C • E).Δ ≤ placeValuation v W.Δ
  change P (Classical.epsilon P)
  apply Classical.epsilon_spec
  let value (C : WeierstrassCurve.VariableChange (RatFunc k)) :
      {x : WithZero (Multiplicative ℤ) // x ≤ 1} :=
    if h : integralAt v (C • E) then ⟨_, integral_discriminant_le_one h⟩ else ⟨0, zero_le_one⟩
  have hint : ∃ C : WeierstrassCurve.VariableChange (RatFunc k), integralAt v (C • E) := by
    obtain ⟨C, h⟩ := E.exists_isIntegral (placeValuation v).valuationSubring
    exact ⟨C, (integralAt_iff v _).mpr h⟩
  obtain ⟨C, hC⟩ := exists_maximalFor_of_wellFoundedGT
    (fun C : WeierstrassCurve.VariableChange (RatFunc k) => integralAt v (C • E)) value hint
  refine ⟨C • E, ⟨C, rfl⟩, hC.1, fun D hD => ?_⟩
  have hle : value D ≤ value C := by
    by_cases h : value C ≤ value D
    · exact hC.2 hD h
    · exact le_of_not_ge h
  simpa only [value, dif_pos hD, dif_pos hC.1, Subtype.mk_le_mk] using hle

private noncomputable def discOrder {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) : ℕ :=
  (-WithZero.log (placeValuation v (minimalModel v E).Δ)).toNat

private theorem minimalModel_discriminant_ne_zero {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    placeValuation v (minimalModel v E).Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := (minimalModel_spec v E).1
  rw [hC]
  exact (map_ne_zero (placeValuation v)).2 (C • E).isUnit_Δ.ne_zero

private theorem discOrder_cast {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    (discOrder v E : ℤ) = -WithZero.log (placeValuation v (minimalModel v E).Δ) := by
  apply Int.toNat_of_nonneg
  apply neg_nonneg.mpr
  rw [WithZero.log_le_iff_le_exp (minimalModel_discriminant_ne_zero v E), WithZero.exp_zero]
  exact integral_discriminant_le_one (minimalModel_spec v E).2.1

private theorem discOrder_eq_zero {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    discOrder v E = 0 ↔ placeValuation v (minimalModel v E).Δ = 1 := by
  rw [← Int.natCast_eq_zero, discOrder_cast, neg_eq_zero]
  constructor
  · intro h
    simpa only [h, WithZero.exp_zero] using
      (WithZero.exp_log (minimalModel_discriminant_ne_zero v E)).symm
  · intro h
    rw [h]
    exact WithZero.log_one

private theorem finite_place_polynomial_unit {k : Type u} [Field k] {p : Polynomial k}
    (hp : p ≠ 0) :
    ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (Polynomial k) in cofinite,
      v.valuation (RatFunc k) (algebraMap (Polynomial k) (RatFunc k) p) = 1 := by
  rw [Filter.eventually_cofinite]
  simp only [IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem, not_not,
    ← Ideal.dvd_span_singleton]
  apply Ideal.finite_factors
  simpa [Ideal.span_singleton_eq_bot] using hp

private theorem finite_place_ratFunc_integral {k : Type u} [Field k] (x : RatFunc k) :
    ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (Polynomial k) in cofinite,
      v.valuation (RatFunc k) x ≤ 1 := by
  filter_upwards [finite_place_polynomial_unit x.denom_ne_zero] with v hv
  rw [← RatFunc.num_div_denom x, map_div₀, hv, div_one]
  exact v.valuation_le_one x.num

private theorem finite_place_ratFunc_unit {k : Type u} [Field k] {x : RatFunc k}
    (hx : x ≠ 0) :
    ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (Polynomial k) in cofinite,
      v.valuation (RatFunc k) x = 1 := by
  filter_upwards [finite_place_polynomial_unit (RatFunc.num_ne_zero hx),
    finite_place_polynomial_unit x.denom_ne_zero] with v hn hd
  rw [← RatFunc.num_div_denom x, map_div₀, hn, hd, div_one]

private theorem discOrder_finiteSupport {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    (Function.support fun v => discOrder v E).Finite := by
  rw [Set.finite_option]
  change {v | discOrder (some v) E ≠ 0}.Finite
  rw [← Filter.eventually_cofinite]
  filter_upwards [finite_place_ratFunc_integral E.a₁, finite_place_ratFunc_integral E.a₂,
    finite_place_ratFunc_integral E.a₃, finite_place_ratFunc_integral E.a₄,
    finite_place_ratFunc_integral E.a₆, finite_place_ratFunc_unit E.isUnit_Δ.ne_zero]
    with v h₁ h₂ h₃ h₄ h₆ hΔ
  have hi : integralAt (some v) E := ⟨h₁, h₂, h₃, h₄, h₆⟩
  have hmax := (minimalModel_spec (some v) E).2.2 1 (by simpa only [one_smul] using hi)
  rw [one_smul, show placeValuation (some v) E.Δ = 1 from hΔ] at hmax
  exact (discOrder_eq_zero (some v) E).2 <|
    le_antisymm (integral_discriminant_le_one (minimalModel_spec (some v) E).2.1) hmax

end OMA.S_mo_169116


open scoped BigOperators ComplexConjugate
open Finset

private theorem bernoulliTwo_fourier (x : UnitAddCircle) :
    HasSum (fun n : ℤ => (1 / (n : ℝ) ^ 2) * (fourier n x).re)
      (((2 * Real.pi) ^ 2 / 2) * periodizedBernoulli 2 x) := by
  obtain ⟨r, hr, rfl⟩ := AddCircle.eq_coe_Ico x
  have h := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun
    (k := 2) (by decide) (Set.Ico_subset_Icc_self hr)
  have hre := ((Complex.hasSum_iff _ _).mp h).1
  rw [periodizedBernoulli, AddCircle.liftIco_coe_apply (by simpa using hr)]
  convert hre using 1
  · funext n
    have hn : (1 / (n : ℂ) ^ 2) = ((1 / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_intCast]
    rw [hn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · have hcast : (((2 * Real.pi) ^ 2 / 2 * bernoulliFun 2 r : ℝ) : ℂ) =
        -(2 * (Real.pi : ℂ) * Complex.I) ^ 2 / (Nat.factorial 2 : ℕ) * bernoulliFun 2 r := by
      rw [mul_pow (2 * (Real.pi : ℂ)) Complex.I, Complex.I_sq, mul_neg_one, neg_neg]
      push_cast
      norm_num
    simpa only [Complex.ofReal_re] using congrArg Complex.re hcast

private theorem fourier_sub (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x - y) = fourier n x * conj (fourier n y) := by
  rw [← fourier_neg, fourier_apply, zsmul_sub, sub_eq_add_neg,
    AddCircle.toCircle_add, Circle.coe_mul, ← neg_smul, ← fourier_apply, ← fourier_apply]

private theorem bernoulliTwo_matrix_nonneg {ι : Type*} (s : Finset ι)
    (x : ι → UnitAddCircle) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, periodizedBernoulli 2 (x i - x j) := by
  have h := hasSum_sum fun i (_ : i ∈ s) =>
    hasSum_sum fun j (_ : j ∈ s) => bernoulliTwo_fourier (x i - x j)
  have hpos : ∀ n : ℤ, 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (1 / (n : ℝ) ^ 2) * (fourier n (x i - x j)).re := by
    intro n
    simp_rw [← Finset.mul_sum, fourier_sub, ← Complex.reCLM_apply,
      ← map_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
    rw [Complex.reCLM_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  have hle := h.tsum_eq ▸ (tsum_nonneg hpos)
  simp_rw [← Finset.mul_sum] at hle
  exact nonneg_of_mul_nonneg_right hle (by positivity)

private theorem bernoulliTwo_neg (x : UnitAddCircle) :
    periodizedBernoulli 2 (-x) = periodizedBernoulli 2 x := by
  have h₁ := bernoulliTwo_fourier (-x)
  have h₂ := bernoulliTwo_fourier x
  simp_rw [fourier_apply, smul_neg, fourier_neg'] at h₁
  simp only [Complex.conj_re] at h₁
  exact mul_left_cancel₀ (by positivity : (2 * Real.pi) ^ 2 / 2 ≠ 0) (h₁.unique h₂)

private theorem bernoulliTwo_zero : periodizedBernoulli 2 0 = 1 / 6 := by
  rw [← QuotientAddGroup.mk_zero, periodizedBernoulli,
    AddCircle.liftIco_coe_apply (by norm_num : (0 : ℝ) ∈ Set.Ico 0 (0 + 1))]
  norm_num

private theorem symmetric_range_sum (f : ℤ → ℝ) (hf : ∀ a, f (-a) = f a)
    (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, f ((i : ℤ) - j)) =
      N * f 0 + 2 * ∑ m ∈ range N, ((N : ℝ) - (m + 1)) * f (m + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ (n := n) (f := fun j => f ((_ : ℤ) - j))]
    simp only [Int.sub_self, Finset.sum_add_distrib]
    rw [ih, Finset.sum_range_succ (f := fun m => ((n.succ : ℝ) - (m + 1)) * f (m + 1))]
    have hsym : ∀ i : ℕ, f ((i : ℤ) - n) = f ((n : ℤ) - i) := by
      intro i
      rw [← hf ((n : ℤ) - i), neg_sub]
    simp_rw [hsym]
    have hsum : (∑ i ∈ range n, f ((n : ℤ) - i)) = ∑ i ∈ range n, f (i + 1) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro i hi
      have hil := Finset.mem_range.mp hi
      congr 1
      omega
    rw [hsum]
    push_cast
    have hsplit : (∑ i ∈ range n, ((n : ℝ) + 1 - ((i : ℝ) + 1)) * f (i + 1)) =
        (∑ i ∈ range n, ((n : ℝ) - ((i : ℝ) + 1)) * f (i + 1)) +
          ∑ i ∈ range n, f (i + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hsplit]
    ring

private theorem bernoulliTwo_weighted (x : UnitAddCircle) (M : ℕ) :
    -((M + 1 : ℕ) : ℝ) / 12 ≤
      ∑ m ∈ range M, ((M : ℝ) - m) * periodizedBernoulli 2 ((m + 1) • x) := by
  have h := bernoulliTwo_matrix_nonneg (range (M + 1)) fun i : ℕ => i • x
  simp_rw [← natCast_zsmul, ← sub_smul] at h
  rw [symmetric_range_sum (fun i : ℤ => periodizedBernoulli 2 (i • x))
    (fun i => by rw [neg_smul, bernoulliTwo_neg]), zero_zsmul, bernoulliTwo_zero,
    Finset.sum_range_succ] at h
  simp only [Nat.cast_succ, add_sub_cancel_right, sub_self, zero_mul, add_zero] at h
  have hsmul (m : ℕ) : ((m : ℤ) + 1) • x = (m + 1 : ℕ) • x := by
    rw [← natCast_zsmul, Nat.cast_succ]
  simp only [hsmul] at h
  have hw (m : ℕ) : (M : ℝ) + 1 - ((m : ℝ) + 1) = (M : ℝ) - m := by ring
  simp only [hw] at h
  push_cast
  linarith

namespace OMA.S_mo_169116

open scoped Classical

private def duplicationNumerator {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (x : R) : R :=
  x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈

private def duplicationDenominator {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

private def tangentNumerator {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (x y : R) : R :=
  3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y

private def tangentDenominator {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (x y : R) : R :=
  2 * y + W.a₁ * x + W.a₃

private theorem duplicationDenominator_eq {R : Type*} [CommRing R]
    {W : WeierstrassCurve R} {x y : R} (h : W.toAffine.Equation x y) :
    duplicationDenominator W x = tangentDenominator W x y ^ 2 := by
  have h' := (W.toAffine.equation_iff x y).mp h
  dsimp [duplicationDenominator, tangentDenominator, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination -4 * h'

private theorem duplicationNumerator_eq {R : Type*} [CommRing R]
    {W : WeierstrassCurve R} {x y : R} (h : W.toAffine.Equation x y) :
    duplicationNumerator W x =
      tangentNumerator W x y ^ 2 + W.a₁ * tangentNumerator W x y * tangentDenominator W x y -
        (W.a₂ + 2 * x) * tangentDenominator W x y ^ 2 := by
  have h' := (W.toAffine.equation_iff x y).mp h
  dsimp [duplicationNumerator, tangentNumerator, tangentDenominator, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * h'

private theorem duplication_x {K : Type*} [Field K]
    {W : WeierstrassCurve K} {x y x' y' : K}
    {h : W.toAffine.Nonsingular x y} {h' : W.toAffine.Nonsingular x' y'}
    (h₂ : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) = .some x' y' h') :
    x' = duplicationNumerator W x / duplicationDenominator W x := by
  rw [two_nsmul] at h₂
  have hy : y ≠ W.toAffine.negY x y := by
    intro he
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq he] at h₂
    exact WeierstrassCurve.Affine.Point.some_ne_zero h' h₂.symm
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy] at h₂
  injection h₂ with hx
  have hD : y - W.toAffine.negY x y = tangentDenominator W x y := by
    dsimp [WeierstrassCurve.Affine.negY, tangentDenominator]
    ring
  have hD₀ : tangentDenominator W x y ≠ 0 := hD ▸ sub_ne_zero.mpr hy
  rw [← hx, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, hD,
    duplicationNumerator_eq h.1, duplicationDenominator_eq h.1]
  change (tangentNumerator W x y / tangentDenominator W x y) ^ 2 +
    W.a₁ * (tangentNumerator W x y / tangentDenominator W x y) - W.a₂ - x - x = _
  field_simp
  <;> ring

private theorem duplication_nonsingular {K : Type*} [Field K] {W : WeierstrassCurve K}
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    duplicationNumerator W x ≠ 0 ∨ duplicationDenominator W x ≠ 0 := by
  rw [duplicationNumerator_eq h.1, duplicationDenominator_eq h.1]
  rcases ((W.toAffine.nonsingular_iff' x y).mp h).2 with hn | hd
  · by_cases hzero : tangentDenominator W x y = 0
    · left
      have hn' : tangentNumerator W x y ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hn).symm
      simp [hzero, hn']
    · exact Or.inr (pow_ne_zero 2 hzero)
  · exact Or.inr (pow_ne_zero 2 hd)

end OMA.S_mo_169116
namespace OMA.S_mo_169116

open Filter IsDedekindDomain
open scoped BigOperators Classical

universe u

private noncomputable def polynomialPlaceOrder {k : Type u} [Field k]
    (p : Polynomial k) (v : HeightOneSpectrum (Polynomial k)) : ℝ :=
  (placeDegree (some v) : ℝ) * -((WithZero.log (v.intValuation p) : ℤ) : ℝ)

private theorem polynomialPlaceOrder_prime {k : Type u} [Field k]
    {p : Polynomial k} (hp : Prime p) :
    HasSum (polynomialPlaceOrder p) (p.natDegree : ℝ) := by
  let v₀ : HeightOneSpectrum (Polynomial k) :=
    ⟨Ideal.span {p}, Ideal.isPrime_span_singleton_of_prime hp,
      by simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero⟩
  refine (hasSum_ite_eq v₀ (p.natDegree : ℝ)).congr_fun fun v => ?_
  by_cases hv : v = v₀
  · subst v
    have hd : placeDegree (some v₀) = p.natDegree :=
      finrank_quotient_span_eq_natDegree
    rw [if_pos rfl, polynomialPlaceOrder, hd, v₀.intValuation_eq_exp_neg_multiplicity hp.ne_zero]
    simp [v₀]
  · rw [if_neg hv, polynomialPlaceOrder]
    have hn : p ∉ v.asIdeal := by
      intro h
      apply hv
      apply HeightOneSpectrum.ext
      have hm : (Ideal.span ({p} : Set (Polynomial k))).IsMaximal :=
        (Ideal.isPrime_span_singleton_of_prime hp).isMaximal_of_ne_bot
          (by simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero)
      exact (hm.eq_of_le v.isPrime.ne_top ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)))).symm
    rw [v.intValuation_eq_one_iff.mpr hn, WithZero.log_one]
    simp

private theorem polynomialPlaceOrder_hasSum {k : Type u} [Field k]
    (p : Polynomial k) :
    HasSum (polynomialPlaceOrder p) (p.natDegree : ℝ) := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    rw [Polynomial.natDegree_zero, Nat.cast_zero]
    refine hasSum_zero.congr_fun fun v => ?_
    simp [polynomialPlaceOrder, WithZero.log_zero]
  | h₂ p hp =>
    rw [Polynomial.natDegree_eq_zero_of_isUnit hp, Nat.cast_zero]
    refine hasSum_zero.congr_fun fun v => ?_
    have hv : v.intValuation p = 1 :=
      v.intValuation_eq_one_iff.mpr (fun h => v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem h hp))
    simp [polynomialPlaceOrder, hv]
  | h₃ a p ha hp ih =>
    rw [Polynomial.natDegree_mul hp.ne_zero ha, Nat.cast_add]
    refine ((polynomialPlaceOrder_prime hp).add ih).congr_fun fun v => ?_
    simp only [polynomialPlaceOrder, Pi.add_apply, map_mul,
      WithZero.log_mul (v.intValuation_ne_zero _ hp.ne_zero) (v.intValuation_ne_zero _ ha),
      Int.cast_add]
    ring

private noncomputable def localPoleDegree {k : Type u} [Field k] (v : Place k)
    (x : RatFunc k) : ℝ :=
  (WithZero.log (max (placeValuation v x) 1) : ℤ)

private theorem localPoleDegree_nonneg {k : Type u} [Field k] (v : Place k)
    (x : RatFunc k) : 0 ≤ localPoleDegree v x := by
  unfold localPoleDegree
  have hm : 1 ≤ max (placeValuation v x) 1 := le_max_right _ _
  have hl := (WithZero.log_le_log one_ne_zero ((zero_lt_one.trans_le hm).ne')).mpr hm
  rw [WithZero.log_one] at hl
  exact_mod_cast hl

private theorem finite_place_pole_eq {k : Type u} [Field k] (x : RatFunc k)
    (v : HeightOneSpectrum (Polynomial k)) :
    (placeDegree (some v) : ℝ) * localPoleDegree (some v) x =
      polynomialPlaceOrder x.denom v := by
  unfold localPoleDegree polynomialPlaceOrder
  change (placeDegree (some v) : ℝ) * ((WithZero.log (max (v.valuation (RatFunc k) x) 1) : ℤ) : ℝ) = _
  by_cases hd : x.denom ∈ v.asIdeal
  · obtain ⟨a, b, hab⟩ := x.isCoprime_num_denom
    have hn : x.num ∉ v.asIdeal := by
      intro h
      apply v.isPrime.ne_top
      exact (Ideal.eq_top_iff_one v.asIdeal).2 (hab ▸ v.asIdeal.add_mem
        (v.asIdeal.mul_mem_left a h) (v.asIdeal.mul_mem_left b hd))
    have hden : v.intValuation x.denom ≤ 1 := v.intValuation_le_one _
    have hden₀ : v.intValuation x.denom ≠ 0 :=
      v.intValuation_ne_zero _ x.denom_ne_zero
    have hval : v.valuation (RatFunc k) x = (v.intValuation x.denom)⁻¹ := by
      conv_lhs => rw [← RatFunc.num_div_denom x]
      rw [map_div₀, v.valuation_eq_one_iff_notMem.mpr hn,
        v.valuation_of_algebraMap, one_div]
    rw [hval, max_eq_left ((one_le_inv₀ (zero_lt_iff.mpr hden₀)).mpr hden), WithZero.log_inv,
      Int.cast_neg]
  · have hden := v.intValuation_eq_one_iff.mpr hd
    have hval : v.valuation (RatFunc k) x ≤ 1 := by
      conv_lhs => rw [← RatFunc.num_div_denom x]
      rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap, hden, div_one]
      exact v.intValuation_le_one _
    simp [hden, max_eq_right hval]

private theorem infty_place_log {k : Type u} [Field k] (x : RatFunc k) :
    WithZero.log (placeValuation none x) = x.intDegree := by
  by_cases hx : x = 0
  · simp [hx]
  · change WithZero.log (RatFunc.inftyValuation k x) = _
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero k hx, WithZero.log_exp]

private theorem infty_place_pole_eq {k : Type u} [Field k] (x : RatFunc k) :
    localPoleDegree none x = max (x.intDegree : ℝ) 0 := by
  by_cases hx : x = 0
  · simp [hx, localPoleDegree]
  have hv₀ : placeValuation none x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  by_cases hv : placeValuation none x ≤ 1
  · have h : x.intDegree ≤ 0 := by
      rw [← infty_place_log, ← WithZero.log_one]
      exact (WithZero.log_le_log hv₀ one_ne_zero).mpr hv
    simp [localPoleDegree, max_eq_right hv, max_eq_right (Int.cast_nonpos.mpr h)]
  · have h : 0 ≤ x.intDegree := by
      rw [← infty_place_log, ← WithZero.log_one]
      exact (WithZero.log_le_log one_ne_zero hv₀).mpr (le_of_not_ge hv)
    rw [localPoleDegree, max_eq_left (le_of_not_ge hv), infty_place_log, max_eq_left]
    exact_mod_cast h

private theorem hasSum_place {k : Type u} [Field k] {f : Place k → ℝ} {r : ℝ}
    (h : HasSum (fun v => f (some v)) r) : HasSum f (r + f none) := by
  let e : Place k ≃ HeightOneSpectrum (Polynomial k) ⊕ PUnit.{u + 1} :=
    Equiv.optionEquivSumPUnit _
  apply (e.symm.hasSum_iff).mp
  apply HasSum.sum
  · exact h
  · simpa [Function.comp_def, e] using (hasSum_fintype fun _ : PUnit.{u + 1} => f none)

set_option maxHeartbeats 500000 in
private theorem ratFunc_product_formula {k : Type u} [Field k] {x : RatFunc k} (hx : x ≠ 0) :
    HasSum (fun v : Place k => (placeDegree v : ℝ) *
      ((WithZero.log (placeValuation v x) : ℤ) : ℝ)) 0 := by
  have h : HasSum (fun v : HeightOneSpectrum (Polynomial k) => (placeDegree (some v) : ℝ) *
      ((WithZero.log (placeValuation (some v) x) : ℤ) : ℝ))
      ((x.denom.natDegree : ℝ) - (x.num.natDegree : ℝ)) := by
    refine ((polynomialPlaceOrder_hasSum x.denom).sub (polynomialPlaceOrder_hasSum x.num)).congr_fun
      fun v => ?_
    dsimp only [polynomialPlaceOrder, Pi.sub_apply, placeValuation]
    have hn := v.intValuation_ne_zero _ (RatFunc.num_ne_zero hx)
    have hd := v.intValuation_ne_zero _ x.denom_ne_zero
    conv_lhs => rw [← RatFunc.num_div_denom x]
    rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
      WithZero.log_div hn hd, Int.cast_sub]
    ring
  have hz : ((x.denom.natDegree : ℝ) - (x.num.natDegree : ℝ)) +
      (placeDegree (none : Place k) : ℝ) * ((WithZero.log (placeValuation none x) : ℤ) : ℝ) = 0 := by
    rw [infty_place_log, RatFunc.intDegree, Int.cast_sub]
    rw [show placeDegree (none : Place k) = 1 from rfl, Nat.cast_one]
    push_cast
    ring
  have hh := hasSum_place (f := fun v : Place k => (placeDegree v : ℝ) *
    ((WithZero.log (placeValuation v x) : ℤ) : ℝ)) h
  rw [hz] at hh
  exact hh

set_option maxHeartbeats 500000 in
private theorem ratFunc_height_hasSum {k : Type u} [Field k] (x : RatFunc k) :
    HasSum (fun v : Place k => (placeDegree v : ℝ) * localPoleDegree v x)
      ((max x.num.natDegree x.denom.natDegree : ℕ) : ℝ) := by
  have h : HasSum (fun v => (placeDegree (some v) : ℝ) * localPoleDegree (some v) x)
      (x.denom.natDegree : ℝ) :=
    (polynomialPlaceOrder_hasSum x.denom).congr_fun fun v => finite_place_pole_eq x v
  have heq : (x.denom.natDegree : ℝ) + (placeDegree (none : Place k) : ℝ) * localPoleDegree none x =
      ((max x.num.natDegree x.denom.natDegree : ℕ) : ℝ) := by
    rw [infty_place_pole_eq, RatFunc.intDegree, Int.cast_sub]
    rw [show placeDegree (none : Place k) = 1 from rfl, Nat.cast_one]
    push_cast
    rw [one_mul, add_max, add_zero]
    congr 1
    ring
  have hh := hasSum_place (f := fun v : Place k => (placeDegree v : ℝ) *
    localPoleDegree v x) h
  rw [heq] at hh
  exact hh

end OMA.S_mo_169116

namespace OMA.S_mo_169116

private def duplicationBezout₀ {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (x : R) : R :=
  -(48 * x ^ 2) - 8 * W.b₂ * x + W.b₂ ^ 2 - 32 * W.b₄

private def duplicationBezout₁ {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (x : R) : R :=
  12 * x ^ 3 - W.b₂ * x ^ 2 - 10 * W.b₄ * x + W.b₂ * W.b₄ - 27 * W.b₆

private theorem duplicationBezout {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (x : R) :
    W.Δ = duplicationBezout₀ W x * duplicationNumerator W x +
      duplicationBezout₁ W x * duplicationDenominator W x := by
  dsimp [duplicationBezout₀, duplicationBezout₁, duplicationNumerator, duplicationDenominator,
    WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

private theorem valuation_duplication_of_pole {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (W : WeierstrassCurve K)
    (hI : W.IsIntegral w.valuationSubring) (x : K) (hx' : 1 < w x) :
    w (duplicationNumerator W x) = w x ^ 4 ∧
      w (duplicationDenominator W x) < w x ^ 4 := by
  obtain ⟨V, hV⟩ := hI.integral
  let A := w.valuationSubring
  let ι : A →+* K := algebraMap A K
  change W = V.map ι at hV
  have hb₂ : w W.b₂ ≤ 1 := by
    rw [hV, WeierstrassCurve.map_b₂]
    exact (V.b₂ : A).property
  have hb₄ : w W.b₄ ≤ 1 := by
    rw [hV, WeierstrassCurve.map_b₄]
    exact (V.b₄ : A).property
  have hb₆ : w W.b₆ ≤ 1 := by
    rw [hV, WeierstrassCurve.map_b₆]
    exact (V.b₆ : A).property
  have hb₈ : w W.b₈ ≤ 1 := by
    rw [hV, WeierstrassCurve.map_b₈]
    exact (V.b₈ : A).property
  have hnum (n : ℕ) : w (n : K) ≤ 1 := by
    exact ((n : A)).property
  have hfour : w (4 : K) ≤ 1 := by exact hnum 4
  have htwo : w (2 : K) ≤ 1 := by exact hnum 2
  have hterm {a : K} (ha : w a ≤ 1) (n : ℕ) : w (a * x ^ n) ≤ w x ^ n := by
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_left' ha
  have hterm' {a : K} (ha : w a ≤ 1) : w (a * x) ≤ w x := by
    simpa only [pow_one] using hterm ha 1
  have h₂₆ : w (2 * W.b₆) ≤ 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' htwo).trans hb₆
  have h₂₄ : w (2 * W.b₄) ≤ 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' htwo).trans hb₄
  have hp (n : ℕ) (hn : n < 4) : w x ^ n < w x ^ 4 := pow_lt_pow_right₀ hx' hn
  have hΦ : w (duplicationNumerator W x) = w x ^ 4 := by
    have h₁ : w (x ^ 4 - W.b₄ * x ^ 2) = w x ^ 4 := by
      rw [w.map_sub_eq_of_lt_left, map_pow]
      rw [map_pow]
      exact (hterm hb₄ 2).trans_lt (hp 2 (by decide))
    have h₂ : w (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x) = w x ^ 4 := by
      rw [w.map_sub_eq_of_lt_left, h₁]
      rw [h₁]
      exact (hterm' h₂₆).trans_lt (by simpa only [pow_one] using hp 1 (by decide))
    rw [duplicationNumerator, w.map_sub_eq_of_lt_left, h₂]
    rw [h₂]
    exact hb₈.trans_lt (by simpa only [pow_zero] using hp 0 (by decide))
  have hΨ : w (duplicationDenominator W x) < w x ^ 4 := by
    unfold duplicationDenominator
    apply lt_of_le_of_lt (w.map_add _ _)
    rw [max_lt_iff]
    refine ⟨?_, hb₆.trans_lt (by simpa only [pow_zero] using hp 0 (by decide))⟩
    apply lt_of_le_of_lt (w.map_add _ _)
    rw [max_lt_iff]
    refine ⟨?_, (hterm' h₂₄).trans_lt (by simpa only [pow_one] using hp 1 (by decide))⟩
    apply lt_of_le_of_lt (w.map_add _ _)
    rw [max_lt_iff]
    exact ⟨(hterm hfour 3).trans_lt (hp 3 (by decide)),
      (hterm hb₂ 2).trans_lt (hp 2 (by decide))⟩
  exact ⟨hΦ, hΨ⟩

private theorem valuation_duplication_bounds {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (W : WeierstrassCurve K)
    (hI : W.IsIntegral w.valuationSubring) (x : K) :
    w W.Δ * (max (w x) 1) ^ 4 ≤ max (w (duplicationNumerator W x)) (w (duplicationDenominator W x))
      ∧ max (w (duplicationNumerator W x)) (w (duplicationDenominator W x)) ≤ (max (w x) 1) ^ 4 := by
  obtain ⟨V, hV⟩ := hI.integral
  let A := w.valuationSubring
  let ι : A →+* K := algebraMap A K
  change W = V.map ι at hV
  have hb₂ : w W.b₂ ≤ 1 := by
    rw [hV, WeierstrassCurve.map_b₂]
    exact (V.b₂ : A).property
  have hb₄ : w W.b₄ ≤ 1 := by
    rw [hV, WeierstrassCurve.map_b₄]
    exact (V.b₄ : A).property
  have hb₆ : w W.b₆ ≤ 1 := by
    rw [hV, WeierstrassCurve.map_b₆]
    exact (V.b₆ : A).property
  have hb₈ : w W.b₈ ≤ 1 := by
    rw [hV, WeierstrassCurve.map_b₈]
    exact (V.b₈ : A).property
  have hΔ : w W.Δ ≤ 1 := by
    rw [hV, WeierstrassCurve.map_Δ]
    exact (V.Δ : A).property
  by_cases hx : w x ≤ 1
  · let z : A := ⟨x, hx⟩
    have hmap (F : WeierstrassCurve A → A → A) (G : WeierstrassCurve K → K → K)
        (h : ι (F V z) = G (V.map ι) (ι z)) : w (G W x) ≤ 1 := by
      rw [hV, ← show ι z = x from rfl, ← h]
      exact (F V z).property
    have hΦ : w (duplicationNumerator W x) ≤ 1 :=
      hmap duplicationNumerator duplicationNumerator (by simp [duplicationNumerator, map_ofNat, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
        WeierstrassCurve.map_b₈])
    have hΨ : w (duplicationDenominator W x) ≤ 1 :=
      hmap duplicationDenominator duplicationDenominator (by simp [duplicationDenominator, map_ofNat, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
        WeierstrassCurve.map_b₆])
    have hC₀ : w (duplicationBezout₀ W x) ≤ 1 :=
      hmap duplicationBezout₀ duplicationBezout₀ (by simp [duplicationBezout₀, map_ofNat, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄])
    have hC₁ : w (duplicationBezout₁ W x) ≤ 1 :=
      hmap duplicationBezout₁ duplicationBezout₁ (by simp [duplicationBezout₁, map_ofNat, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆])
    simp only [max_eq_right hx, one_pow, mul_one, max_le_iff, hΦ, hΨ, and_true]
    rw [duplicationBezout W x]
    apply w.map_add_le <;> rw [map_mul]
    · exact le_max_of_le_left (mul_le_of_le_one_left' hC₀)
    · exact le_max_of_le_right (mul_le_of_le_one_left' hC₁)
  · have hx' := lt_of_not_ge hx
    obtain ⟨hΦ, hΨ⟩ := valuation_duplication_of_pole w W hI x hx'
    rw [max_eq_left hx'.le, hΦ, max_eq_left hΨ.le]
    exact ⟨mul_le_of_le_one_left' hΔ, le_rfl⟩

end OMA.S_mo_169116

namespace OMA.S_mo_169116

open scoped Classical BigOperators
open Filter

universe u

private noncomputable def localDuplicationDefect {k : Type u} [Field k]
    (v : Place k) (E : WeierstrassCurve (RatFunc k)) (x : RatFunc k) : ℝ :=
  4 * localPoleDegree v x - ((WithZero.log
    (max (placeValuation v (duplicationNumerator E x))
      (placeValuation v (duplicationDenominator E x))) : ℤ) : ℝ)

private theorem localDuplicationDefect_bounds {k : Type u} [Field k]
    (v : Place k) {E : WeierstrassCurve (RatFunc k)} [E.IsElliptic]
    (hI : integralAt v E) (x : RatFunc k) :
    0 ≤ localDuplicationDefect v E x ∧
      localDuplicationDefect v E x ≤ -((WithZero.log (placeValuation v E.Δ) : ℤ) : ℝ) := by
  let w := placeValuation v
  obtain ⟨hl, hu⟩ := valuation_duplication_bounds w E ((integralAt_iff v E).mp hI) x
  have hm : max (w x) 1 ≠ 0 := (zero_lt_one.trans_le (le_max_right _ _)).ne'
  have hΔ : w E.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr E.isUnit_Δ.ne_zero
  have hn : max (w (duplicationNumerator E x)) (w (duplicationDenominator E x)) ≠ 0 :=
    ((zero_lt_iff.mpr (mul_ne_zero hΔ (pow_ne_zero _ hm))).trans_le hl).ne'
  have hlo := (WithZero.log_le_log (mul_ne_zero hΔ (pow_ne_zero 4 hm)) hn).mpr hl
  have hup := (WithZero.log_le_log hn (pow_ne_zero 4 hm)).mpr hu
  rw [WithZero.log_mul hΔ (pow_ne_zero 4 hm), WithZero.log_pow] at hlo
  rw [WithZero.log_pow] at hup
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hlo hup
  unfold localDuplicationDefect localPoleDegree
  dsimp only [w] at hlo hup
  constructor <;> exact_mod_cast (by omega : _)

private theorem localDuplicationDefect_good {k : Type u} [Field k]
    (v : Place k) {E : WeierstrassCurve (RatFunc k)} [E.IsElliptic]
    (hI : integralAt v E) (hΔ : placeValuation v E.Δ = 1) (x : RatFunc k) :
    localDuplicationDefect v E x = 0 := by
  obtain ⟨hl, hu⟩ := localDuplicationDefect_bounds v hI x
  rw [hΔ, WithZero.log_one, Int.cast_zero, neg_zero] at hu
  exact le_antisymm hu hl

private theorem duplicationDenominator_ne_zero {K : Type*} [Field K]
    {W : WeierstrassCurve K} {x y : K} {h : W.toAffine.Nonsingular x y}
    (h₂ : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) ≠ 0) :
    duplicationDenominator W x ≠ 0 := by
  rw [duplicationDenominator_eq h.1]
  apply pow_ne_zero 2
  intro hz
  have he : y = W.toAffine.negY x y := by
    dsimp [tangentDenominator] at hz
    dsimp [WeierstrassCurve.Affine.negY]
    linear_combination hz
  exact h₂ (by rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_eq he])

private theorem localPoleDegree_duplication {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) {x y x' y' : RatFunc k}
    {h : E.toAffine.Nonsingular x y} {h' : E.toAffine.Nonsingular x' y'}
    (h₂ : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) = .some x' y' h') :
    localPoleDegree v x' = 4 * localPoleDegree v x - localDuplicationDefect v E x -
      ((WithZero.log (placeValuation v (duplicationDenominator E x)) : ℤ) : ℝ) := by
  let w := placeValuation v
  let a := w (duplicationNumerator E x)
  let b := w (duplicationDenominator E x)
  have hb : b ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (duplicationDenominator_ne_zero (h₂ ▸ WeierstrassCurve.Affine.Point.some_ne_zero h'))
  have hn : max a b ≠ 0 := ((zero_lt_iff.mpr hb).trans_le (le_max_right _ _)).ne'
  have hmax : max (a / b) 1 = max a b / b := by
    conv_lhs => rw [← div_self hb]
    simp only [div_eq_mul_inv, max_mul_mul_right]
  have hval : w x' = a / b := by
    rw [duplication_x h₂, map_div₀]
  unfold localPoleDegree localDuplicationDefect
  change ((WithZero.log (max (w x') 1) : ℤ) : ℝ) = _
  rw [hval, hmax, WithZero.log_div hn hb, Int.cast_sub]
  dsimp only [a, b, w, localPoleDegree]
  ring

private theorem doublingNormalized_tendsto {a e : ℕ → ℝ} {C : ℝ}
    (hrec : ∀ n, a (n + 1) = 4 * a n - e n)
    (hbounded : ∀ n, |e n| ≤ C) :
    Tendsto (fun n => a n / (2 * (4 : ℝ) ^ n)) atTop
      (nhds (a 0 / 2 - ∑' n, e n / (2 * (4 : ℝ) ^ (n + 1)))) := by
  let b (n : ℕ) := e n / (2 * (4 : ℝ) ^ (n + 1))
  have hs : Summable b := by
    apply ((summable_geometric_of_norm_lt_one (x := (4 : ℝ)⁻¹) (by norm_num)).mul_left
      (C / 8)).of_norm_bounded
    intro n
    change ‖e n / (2 * (4 : ℝ) ^ (n + 1))‖ ≤ C / 8 * ((4 : ℝ)⁻¹) ^ n
    rw [Real.norm_eq_abs, abs_div,
      abs_of_nonneg (show 0 ≤ 2 * (4 : ℝ) ^ (n + 1) by positivity), pow_succ, inv_pow]
    calc
      |e n| / (2 * ((4 : ℝ) ^ n * 4)) ≤ C / (2 * ((4 : ℝ) ^ n * 4)) :=
        div_le_div_of_nonneg_right (hbounded n) (by positivity)
      _ = _ := by ring
  have htel (n : ℕ) :
      a n / (2 * (4 : ℝ) ^ n) = a 0 / 2 - ∑ i ∈ Finset.range n, b i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ← ih, hrec n]
      unfold b
      rw [pow_succ]
      field_simp
      <;> ring
  simp_rw [htel]
  exact tendsto_const_nhds.sub hs.hasSum.tendsto_sum_nat

end OMA.S_mo_169116

namespace OMA.S_mo_169116

open scoped Classical BigOperators
open Finset

universe u

private def scaleChange {K : Type*} [Field K] (a : Kˣ) : WeierstrassCurve.VariableChange K :=
  ⟨a, 0, 0, 0⟩

private theorem exists_integral_scale {k : Type u} [Field k] (v : Place k)
    (W : WeierstrassCurve (RatFunc k)) :
    ∃ a : (RatFunc k)ˣ, 1 ≤ placeValuation v a ∧ integralAt v (scaleChange a • W) := by
  let f : Fin 6 → RatFunc k := ![1, W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]
  let w := placeValuation v
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => w (f i)) univ_nonempty
  have hb : 1 ≤ w (f i) := by
    have h := hi 0 (mem_univ _)
    simpa [f] using h
  have hpos := zero_lt_one.trans_le hb
  let a := Units.mk0 (f i) ((Valuation.ne_zero_iff _).mp hpos.ne')
  have hbound (b : RatFunc k) (n : ℕ) (hn : 1 ≤ n) (h : w b ≤ w (f i)) :
      w ((↑a⁻¹ : RatFunc k) ^ n * b) ≤ 1 := by
    rw [map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀, inv_pow]
    exact (inv_mul_le_one₀ (pow_pos hpos _)).2 (h.trans ((by simpa only [pow_one] using pow_le_pow_right₀ hb hn)))
  refine ⟨a, hb, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hbound W.a₁ 1 (by decide) (hi 1 (mem_univ _))
    simpa [scaleChange, WeierstrassCurve.variableChange_a₁] using h
  · have h := hbound W.a₂ 2 (by decide) (hi 2 (mem_univ _))
    simpa [scaleChange, WeierstrassCurve.variableChange_a₂] using h
  · have h := hbound W.a₃ 3 (by decide) (hi 3 (mem_univ _))
    simpa [scaleChange, WeierstrassCurve.variableChange_a₃] using h
  · have h := hbound W.a₄ 4 (by decide) (hi 4 (mem_univ _))
    simpa [scaleChange, WeierstrassCurve.variableChange_a₄] using h
  · have h := hbound W.a₆ 6 (by decide) (hi 5 (mem_univ _))
    simpa [scaleChange, WeierstrassCurve.variableChange_a₆] using h

private theorem scale_duplication_numerator {K : Type*} [Field K]
    (W : WeierstrassCurve K) (a : Kˣ) (x : K) :
    duplicationNumerator (scaleChange a • W) ((↑a⁻¹ : K) ^ 2 * x) =
      (↑a⁻¹ : K) ^ 8 * duplicationNumerator W x := by
  simp only [duplicationNumerator, WeierstrassCurve.variableChange_b₄,
    WeierstrassCurve.variableChange_b₆, WeierstrassCurve.variableChange_b₈, scaleChange,
    mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 4 ≠ 0), add_zero]
  ring

private theorem scale_duplication_denominator {K : Type*} [Field K]
    (W : WeierstrassCurve K) (a : Kˣ) (x : K) :
    duplicationDenominator (scaleChange a • W) ((↑a⁻¹ : K) ^ 2 * x) =
      (↑a⁻¹ : K) ^ 6 * duplicationDenominator W x := by
  simp only [duplicationDenominator, WeierstrassCurve.variableChange_b₂,
    WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆, scaleChange,
    mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), add_zero]
  ring

private theorem log_max_mul_bounds (a b : WithZero (Multiplicative ℤ)) (ha : 1 ≤ a) :
    WithZero.log (max b 1) ≤ WithZero.log (max (a * b) 1) ∧
      WithZero.log (max (a * b) 1) ≤ WithZero.log a + WithZero.log (max b 1) := by
  have ha₀ := (zero_lt_one.trans_le ha).ne'
  have hm₀ (c : WithZero (Multiplicative ℤ)) : max c 1 ≠ 0 :=
    (zero_lt_one.trans_le (le_max_right _ _)).ne'
  refine ⟨(WithZero.log_le_log (hm₀ _) (hm₀ _)).2 ?_, ?_⟩
  · exact max_le_max (le_mul_of_one_le_left' ha) le_rfl
  · rw [← WithZero.log_mul ha₀ (hm₀ _)]
    apply (WithZero.log_le_log (hm₀ _) (mul_ne_zero ha₀ (hm₀ _))).2
    exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le) (by simpa only [one_mul] using mul_le_mul' ha (le_max_right b 1))

set_option maxHeartbeats 500000 in
private theorem localDuplicationDefect_bounded {k : Type u} [Field k]
    (v : Place k) (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |localDuplicationDefect v E x| ≤ B := by
  obtain ⟨a, ha, hI⟩ := exists_integral_scale v E
  let w := placeValuation v
  let V := scaleChange a • E
  let b := w (a : RatFunc k)
  let L : ℝ := ((WithZero.log b : ℤ) : ℝ)
  have hb₀ : b ≠ 0 := (zero_lt_one.trans_le ha).ne'
  have hL : 0 ≤ L := by
    have hh := (WithZero.log_le_log one_ne_zero hb₀).mpr ha
    rw [WithZero.log_one] at hh
    dsimp only [L]
    exact_mod_cast hh
  have hδ : w V.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr V.isUnit_Δ.ne_zero
  let d : ℝ := -((WithZero.log (w V.Δ) : ℤ) : ℝ)
  have hd : 0 ≤ d := by
    obtain ⟨hl, hu⟩ := localDuplicationDefect_bounds v hI 0
    exact hl.trans hu
  refine ⟨d + 8 * L, by positivity, ?_⟩
  intro x
  let z : RatFunc k := (↑a⁻¹ : RatFunc k) ^ 2 * x
  have hx : w x = b ^ 2 * w z := by
    have hh : w z = (b ^ 2)⁻¹ * w x := by
      simp [z, b, map_mul, map_pow, Units.val_inv_eq_inv_val, inv_pow]
    rw [hh, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hb₀), one_mul]
  have hxp := log_max_mul_bounds (b ^ 2) (w z) (one_le_pow₀ ha)
  rw [← hx, WithZero.log_pow, nsmul_eq_mul, Nat.cast_ofNat] at hxp
  let N := max (w (duplicationNumerator E x)) (w (duplicationDenominator E x))
  let N' := max (w (duplicationNumerator V z)) (w (duplicationDenominator V z))
  have hnum (s : ℕ) (t : RatFunc k) :
      w ((↑a⁻¹ : RatFunc k) ^ s * t) = (b ^ s)⁻¹ * w t := by
    simp [b, map_mul, map_pow, Units.val_inv_eq_inv_val, inv_pow]
  have hn₁ : w (duplicationNumerator E x) = b ^ 8 * w (duplicationNumerator V z) := by
    rw [show duplicationNumerator V z = _ from scale_duplication_numerator E a x, hnum,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb₀), one_mul]
  have hn₂ : w (duplicationDenominator E x) = b ^ 6 * w (duplicationDenominator V z) := by
    rw [show duplicationDenominator V z = _ from scale_duplication_denominator E a x, hnum,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb₀), one_mul]
  have hN₁ : N' ≤ N := by
    dsimp only [N', N]
    rw [hn₁, hn₂]
    exact max_le_max (le_mul_of_one_le_left' (one_le_pow₀ ha))
      (le_mul_of_one_le_left' (one_le_pow₀ ha))
  have hN₂ : N ≤ b ^ 8 * N' := by
    dsimp only [N]
    rw [hn₁, hn₂]
    refine max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le) ?_
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (show 6 ≤ 8 by decide)) zero_le).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)
  have hn₀' : N' ≠ 0 := by
    have hl := (valuation_duplication_bounds w V ((integralAt_iff v V).mp hI) z).1
    have hm : 0 < max (w z) 1 := zero_lt_one.trans_le (le_max_right _ _)
    exact ((mul_pos (zero_lt_iff.mpr hδ) (pow_pos hm 4)).trans_le hl).ne'
  have hn₀ := ((zero_lt_iff.mpr hn₀').trans_le hN₁).ne'
  have hln₁ := (WithZero.log_le_log hn₀' hn₀).mpr hN₁
  have hln₂ := (WithZero.log_le_log hn₀ (mul_ne_zero (pow_ne_zero 8 hb₀) hn₀')).mpr hN₂
  rw [WithZero.log_mul (pow_ne_zero 8 hb₀) hn₀', WithZero.log_pow, nsmul_eq_mul,
    Nat.cast_ofNat] at hln₂
  obtain ⟨he₁, he₂⟩ := localDuplicationDefect_bounds v hI z
  change _ ≤ d at he₂
  change 0 ≤ 4 * localPoleDegree v z - ((WithZero.log N' : ℤ) : ℝ) at he₁
  change 4 * localPoleDegree v z - ((WithZero.log N' : ℤ) : ℝ) ≤ d at he₂
  have hxp₁ : localPoleDegree v z ≤ localPoleDegree v x := by
    dsimp only [localPoleDegree, w] at *
    exact_mod_cast hxp.1
  have hxp₂ : localPoleDegree v x ≤ 2 * L + localPoleDegree v z := by
    dsimp only [localPoleDegree, L, w] at *
    exact_mod_cast hxp.2
  have hn₁r : ((WithZero.log N' : ℤ) : ℝ) ≤ ((WithZero.log N : ℤ) : ℝ) := by exact_mod_cast hln₁
  have hn₂r : ((WithZero.log N : ℤ) : ℝ) ≤ 8 * L + ((WithZero.log N' : ℤ) : ℝ) := by
    dsimp only [L]
    exact_mod_cast hln₂
  apply abs_le.2
  change -(d + 8 * L) ≤ 4 * localPoleDegree v x - ((WithZero.log N : ℤ) : ℝ) ∧
    4 * localPoleDegree v x - ((WithZero.log N : ℤ) : ℝ) ≤ d + 8 * L
  constructor <;> linarith

end OMA.S_mo_169116

namespace OMA.S_mo_169116

open scoped BigOperators Classical
open Filter Finset IsDedekindDomain

universe u

private noncomputable def affineX {k : Type u} [Field k] {E : WeierstrassCurve (RatFunc k)} :
    E.toAffine.Point → RatFunc k
  | .zero => 0
  | .some x _ _ => x

private theorem doubling_defect_finite {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    {v : Place k | ∃ x, localDuplicationDefect v E x ≠ 0}.Finite := by
  rw [Set.finite_option]
  have heq : {v : HeightOneSpectrum (Polynomial k) | ∃ x,
      localDuplicationDefect (some v) E x ≠ 0} =
      {v | ¬ ∀ x, localDuplicationDefect (some v) E x = 0} := by
    ext v
    simp only [Set.mem_setOf_eq, not_forall]
  change {v : HeightOneSpectrum (Polynomial k) | ∃ x,
    localDuplicationDefect (some v) E x ≠ 0}.Finite
  rw [heq, ← Filter.eventually_cofinite]
  filter_upwards [finite_place_ratFunc_integral E.a₁, finite_place_ratFunc_integral E.a₂,
    finite_place_ratFunc_integral E.a₃, finite_place_ratFunc_integral E.a₄,
    finite_place_ratFunc_integral E.a₆, finite_place_ratFunc_unit E.isUnit_Δ.ne_zero]
    with v h₁ h₂ h₃ h₄ h₆ hΔ
  exact fun x => localDuplicationDefect_good (some v) ⟨h₁, h₂, h₃, h₄, h₆⟩ hΔ x

private noncomputable def globalDuplicationDefect {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) (x : RatFunc k) : ℝ :=
  ∑' v : Place k, (placeDegree v : ℝ) * localDuplicationDefect v E x

private theorem globalDuplicationDefect_hasSum {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] (x : RatFunc k) :
    HasSum (fun v : Place k => (placeDegree v : ℝ) * localDuplicationDefect v E x)
      (globalDuplicationDefect E x) := by
  classical
  let s := (doubling_defect_finite E).toFinset
  have h : HasSum (fun v : Place k => (placeDegree v : ℝ) * localDuplicationDefect v E x)
      (∑ v ∈ s, (placeDegree v : ℝ) * localDuplicationDefect v E x) := by
    refine hasSum_sum_of_ne_finset_zero fun v hv => ?_
    have hz : localDuplicationDefect v E x = 0 := by
      by_contra hn
      exact hv ((doubling_defect_finite E).mem_toFinset.mpr ⟨x, hn⟩)
    rw [hz, mul_zero]
  exact h.summable.hasSum

private theorem globalDuplicationDefect_bounded {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    ∃ B : ℝ, ∀ x, |globalDuplicationDefect E x| ≤ B := by
  classical
  choose B hB hBound using fun v => localDuplicationDefect_bounded v E
  let s := (doubling_defect_finite E).toFinset
  refine ⟨∑ v ∈ s, (placeDegree v : ℝ) * B v, fun x => ?_⟩
  have h : HasSum (fun v : Place k => (placeDegree v : ℝ) * localDuplicationDefect v E x)
      (∑ v ∈ s, (placeDegree v : ℝ) * localDuplicationDefect v E x) := by
    refine hasSum_sum_of_ne_finset_zero fun v hv => ?_
    have hz : localDuplicationDefect v E x = 0 := by
      by_contra hn
      exact hv ((doubling_defect_finite E).mem_toFinset.mpr ⟨x, hn⟩)
    rw [hz, mul_zero]
  rw [show globalDuplicationDefect E x = _ from h.tsum_eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro v _
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hBound v x) (Nat.cast_nonneg _)

private theorem xHeight_doubling {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] (P : E.toAffine.Point)
    (h₂ : (2 : ℕ) • P ≠ 0) :
    xHeight ((2 : ℕ) • P) = 4 * xHeight P - globalDuplicationDefect E (affineX P) := by
  have hP : P ≠ 0 := by
    intro he
    apply h₂
    simp [he]
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    cases hQ : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) with
    | zero => exact (h₂ hQ).elim
    | some x' y' h' =>
      have hψ := ratFunc_product_formula (duplicationDenominator_ne_zero h₂)
      have hsum := (((ratFunc_height_hasSum x).mul_left (4 : ℝ)).sub
        (globalDuplicationDefect_hasSum E x)).sub hψ
      have hsum' : HasSum (fun v : Place k => (placeDegree v : ℝ) * localPoleDegree v x')
          (4 * xHeight (.some x y h) - globalDuplicationDefect E x) := by
        rw [sub_zero] at hsum
        refine hsum.congr_fun fun v => ?_
        rw [localPoleDegree_duplication v E hQ]
        ring
      exact (ratFunc_height_hasSum x').unique hsum'

private theorem canonicalHeight_doubling_series {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] (P : E.toAffine.Point)
    (hP : nonTorsion P) :
    canonicalHeight P = xHeight P / 2 -
      ∑' n : ℕ, globalDuplicationDefect E (affineX ((2 ^ n : ℕ) • P)) /
        (2 * (4 : ℝ) ^ (n + 1)) := by
  obtain ⟨B, hB⟩ := globalDuplicationDefect_bounded E
  have hrec (n : ℕ) :
      xHeight ((2 ^ (n + 1) : ℕ) • P) = 4 * xHeight ((2 ^ n : ℕ) • P) -
        globalDuplicationDefect E (affineX ((2 ^ n : ℕ) • P)) := by
    have hx := hP (2 ^ (n + 1)) (pow_ne_zero _ (by decide))
    rw [pow_succ, mul_nsmul] at hx ⊢
    exact xHeight_doubling E _ hx
  have ht := doublingNormalized_tendsto (a := fun n => xHeight ((2 ^ n : ℕ) • P)) hrec
    (fun n => hB (affineX ((2 ^ n : ℕ) • P)))
  simp only [pow_zero, one_nsmul] at ht
  exact ht.limUnder_eq

end OMA.S_mo_169116

namespace OMA.S_mo_169116

open scoped Classical BigOperators
open Finset Filter

universe u

private noncomputable def pointDuplicationDefect {k : Type u} [Field k]
    (v : Place k) (E : WeierstrassCurve (RatFunc k)) (Q : E.toAffine.Point) : ℝ :=
  match Q with
  | .zero => 0
  | .some x _ _ => localDuplicationDefect v E x

private noncomputable def pointPoleDegree {k : Type u} [Field k]
    (v : Place k) {E : WeierstrassCurve (RatFunc k)} (Q : E.toAffine.Point) : ℝ :=
  localPoleDegree v (affineX Q)

private theorem localPoleDegree_zero {k : Type u} [Field k] (v : Place k) :
    localPoleDegree v 0 = 0 := by simp [localPoleDegree]

private theorem pointPoleDegree_hasSum {k : Type u} [Field k]
    {E : WeierstrassCurve (RatFunc k)} (Q : E.toAffine.Point) :
    HasSum (fun v : Place k => (placeDegree v : ℝ) * pointPoleDegree v Q) (xHeight Q) := by
  cases Q with
  | zero => simpa [pointPoleDegree, affineX, xHeight, localPoleDegree_zero] using
      (hasSum_zero (β := Place k) (α := ℝ))
  | some x y h => exact ratFunc_height_hasSum x

private theorem duplicationDenominator_eq_zero_of_double_eq_zero {K : Type*} [Field K]
    {W : WeierstrassCurve K} {x y : K} {h : W.toAffine.Nonsingular x y}
    (h₂ : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) = 0) :
    duplicationDenominator W x = 0 := by
  have hy : y = W.toAffine.negY x y := by
    by_contra hn
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hn] at h₂
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ h₂
  rw [duplicationDenominator_eq h.1]
  have he : tangentDenominator W x y = 0 := by
    dsimp [WeierstrassCurve.Affine.negY] at hy
    dsimp [tangentDenominator]
    linear_combination hy
  simp [he]

private theorem pointDuplicationDefect_bounded {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Q : E.toAffine.Point, |pointDuplicationDefect v E Q| ≤ B := by
  obtain ⟨B, h0, h⟩ := localDuplicationDefect_bounded v E
  refine ⟨B, h0, fun Q => ?_⟩
  cases Q with
  | zero => simpa [pointDuplicationDefect] using h0
  | some x y hx => exact h x

private theorem pointDuplicationDefect_hasSum {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] (Q : E.toAffine.Point) :
    HasSum (fun v : Place k => (placeDegree v : ℝ) * pointDuplicationDefect v E Q)
      (4 * xHeight Q - xHeight ((2 : ℕ) • Q)) := by
  cases Q with
  | zero =>
    change HasSum (fun v : Place k => (placeDegree v : ℝ) * 0)
      (4 * xHeight (0 : E.toAffine.Point) - xHeight ((2 : ℕ) • (0 : E.toAffine.Point)))
    rw [nsmul_zero]
    simpa [xHeight] using (hasSum_zero (β := Place k) (α := ℝ))
  | some x y h =>
    by_cases h₂ : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) = 0
    · have hψ : duplicationDenominator E x = 0 :=
        duplicationDenominator_eq_zero_of_double_eq_zero h₂
      have hφ : duplicationNumerator E x ≠ 0 :=
        (duplication_nonsingular h).resolve_right (not_not_intro hψ)
      rw [h₂]
      change HasSum (fun v : Place k => (placeDegree v : ℝ) * localDuplicationDefect v E x)
        (4 * (max x.num.natDegree x.denom.natDegree : ℕ) - 0)
      refine (((ratFunc_height_hasSum x).mul_left 4).sub
        (ratFunc_product_formula hφ)).congr_fun fun v => ?_
      simp only [Pi.sub_apply, localDuplicationDefect, hψ, map_zero, max_eq_left zero_le]
      ring
    · have hg := xHeight_doubling E (.some x y h) h₂
      change _ = 4 * xHeight (.some x y h) - globalDuplicationDefect E x at hg
      rw [show 4 * xHeight (.some x y h) - xHeight ((2 : ℕ) • (.some x y h)) =
          globalDuplicationDefect E x by linarith]
      exact globalDuplicationDefect_hasSum E x

private noncomputable def normalizedLocalHeight {k : Type u} [Field k]
    (v : Place k) (E : WeierstrassCurve (RatFunc k)) (Q : E.toAffine.Point) : ℝ :=
  pointPoleDegree v Q / 2 -
    (∑' n : ℕ, pointDuplicationDefect v E ((2 ^ n : ℕ) • Q) / (2 * (4 : ℝ) ^ (n + 1))) -
    ((WithZero.log (placeValuation v E.Δ) : ℤ) : ℝ) / 12

private theorem summable_defect_series {e : ℕ → ℝ} {B : ℝ}
    (hB : ∀ n, |e n| ≤ B) :
    Summable (fun n => e n / (2 * (4 : ℝ) ^ (n + 1))) := by
  apply ((summable_geometric_of_norm_lt_one (x := (4 : ℝ)⁻¹) (by norm_num)).mul_left
    (B / 8)).of_norm_bounded
  intro n
  change ‖e n / (2 * (4 : ℝ) ^ (n + 1))‖ ≤ B / 8 * ((4 : ℝ)⁻¹) ^ n
  rw [Real.norm_eq_abs, abs_div,
    abs_of_nonneg (show 0 ≤ 2 * (4 : ℝ) ^ (n + 1) by positivity), pow_succ, inv_pow]
  calc
    |e n| / (2 * ((4 : ℝ) ^ n * 4)) ≤ B / (2 * ((4 : ℝ) ^ n * 4)) :=
      div_le_div_of_nonneg_right (hB n) (by positivity)
    _ = _ := by ring

private theorem normalizedLocalHeight_hasSum {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] (Q : E.toAffine.Point) :
    HasSum (fun v => (placeDegree v : ℝ) * normalizedLocalHeight v E Q)
      (canonicalHeight Q) := by
  classical
  let s := (doubling_defect_finite E).toFinset
  let q (n : ℕ) := (2 ^ n : ℕ) • Q
  let e (v : Place k) (n : ℕ) :=
    (placeDegree v : ℝ) * (pointDuplicationDefect v E (q n) / (2 * (4 : ℝ) ^ (n + 1)))
  let a (n : ℕ) := xHeight (q n)
  let b (n : ℕ) := ∑ v ∈ s, (placeDegree v : ℝ) * pointDuplicationDefect v E (q n)
  have hzero (v : Place k) (hv : v ∉ s) (R : E.toAffine.Point) :
      pointDuplicationDefect v E R = 0 := by
    cases R with
    | zero => rfl
    | some x y h =>
      by_contra hx
      exact hv ((Set.Finite.mem_toFinset _).2 ⟨x, hx⟩)
  choose B hB₀ hB using fun v : Place k => pointDuplicationDefect_bounded v E
  have hsum (n : ℕ) :
      HasSum (fun v => (placeDegree v : ℝ) * pointDuplicationDefect v E (q n)) (b n) :=
    hasSum_sum_of_ne_finset_zero fun v hv => by rw [hzero v hv, mul_zero]
  have hrec (n : ℕ) : a (n + 1) = 4 * a n - b n := by
    have hb := (hsum n).unique (pointDuplicationDefect_hasSum E (q n))
    dsimp only [a]
    rw [show q (n + 1) = (2 : ℕ) • q n by simp [q, pow_succ, mul_nsmul], hb]
    ring
  have hbounded (n : ℕ) : |b n| ≤ ∑ v ∈ s, (placeDegree v : ℝ) * B v := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro v _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hB v _) (Nat.cast_nonneg _)
  have hheight : canonicalHeight Q = xHeight Q / 2 -
      ∑' n : ℕ, b n / (2 * (4 : ℝ) ^ (n + 1)) := by
    have ht := doublingNormalized_tendsto hrec hbounded
    have hq : q 0 = Q := by simp [q]
    rw [show a 0 = xHeight Q from congrArg xHeight hq] at ht
    exact ht.limUnder_eq
  rw [hheight]
  have he (v : Place k) : Summable (e v) :=
    (summable_defect_series (fun n => hB v (q n))).mul_left (placeDegree v : ℝ)
  have hs (v : Place k) (hv : v ∉ s) : (∑' n, e v n) = 0 := by
    have hz (n : ℕ) : e v n = 0 := by simp [e, hzero v hv]
    simp [hz]
  have hse : HasSum (fun v => ∑' n, e v n) (∑' n, b n / (2 * (4 : ℝ) ^ (n + 1))) := by
    have hb (n : ℕ) : b n / (2 * (4 : ℝ) ^ (n + 1)) = ∑ v ∈ s, e v n := by
      simp only [b, e, Finset.sum_div, mul_div_assoc]
    simp_rw [hb]
    have ht := hasSum_sum fun v (_ : v ∈ s) => (he v).hasSum
    rw [ht.tsum_eq]
    exact hasSum_sum_of_ne_finset_zero hs
  have hp := (pointPoleDegree_hasSum Q).div_const (2 : ℝ)
  have hd := (ratFunc_product_formula E.isUnit_Δ.ne_zero).div_const (12 : ℝ)
  rw [zero_div] at hd
  rw [← sub_zero (xHeight Q / 2 - _)]
  refine ((hp.sub hse).sub hd).congr_fun fun v => ?_
  simp only [Pi.sub_apply, Pi.div_apply, normalizedLocalHeight, e, tsum_mul_left]
  ring

end OMA.S_mo_169116

namespace OMA.S_mo_169116

open scoped Classical BigOperators
open Filter

universe u

private def changeX {K : Type*} [Field K] (C : WeierstrassCurve.VariableChange K) (x : K) : K :=
  (↑C.u⁻¹ : K) ^ 2 * (x - C.r)

private theorem change_duplication_denominator {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) (x : K) :
    duplicationDenominator (C • W) (changeX C x) =
      (↑C.u⁻¹ : K) ^ 6 * duplicationDenominator W x := by
  simp only [changeX, duplicationDenominator, WeierstrassCurve.variableChange_b₂,
    WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆]
  ring

private theorem change_duplication_numerator {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) (x : K) :
    duplicationNumerator (C • W) (changeX C x) =
      (↑C.u⁻¹ : K) ^ 8 *
        (duplicationNumerator W x - C.r * duplicationDenominator W x) := by
  simp only [changeX, duplicationNumerator, duplicationDenominator,
    WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆,
    WeierstrassCurve.variableChange_b₈]
  ring

private theorem affine_localPoleDegree_le {k : Type u} [Field k] (v : Place k)
    (a b x : RatFunc k) :
    localPoleDegree v (a * x + b) ≤ localPoleDegree v x +
      ((WithZero.log (max (max (placeValuation v a) (placeValuation v b)) 1) : ℤ) : ℝ) := by
  let w := placeValuation v
  let A := max (max (w a) (w b)) 1
  let X := max (w x) 1
  have hA : 1 ≤ A := le_max_right _ _
  have hX : 1 ≤ X := le_max_right _ _
  have h : max (w (a * x + b)) 1 ≤ A * X := by
    apply max_le
    · exact w.map_add_le (g := A * X) (by
        rw [map_mul]
        exact mul_le_mul' ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _))
        (by
          simpa only [mul_one] using
            (mul_le_mul' (show w b ≤ A from (le_max_right _ _).trans (le_max_left _ _)) hX))
    · exact one_le_mul_of_one_le_of_one_le hA hX
  have hp (z : WithZero (Multiplicative ℤ)) : max z 1 ≠ 0 :=
    (zero_lt_one.trans_le (le_max_right _ _)).ne'
  have hlog := (WithZero.log_le_log (hp _) (mul_ne_zero (hp _) (hp _))).2 h
  rw [WithZero.log_mul (hp _) (hp _), add_comm (WithZero.log A)] at hlog
  unfold localPoleDegree
  exact_mod_cast hlog

private theorem change_localPoleDegree_bounded {k : Type u} [Field k] (v : Place k)
    (C : WeierstrassCurve.VariableChange (RatFunc k)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |localPoleDegree v (changeX C x) - localPoleDegree v x| ≤ B := by
  let a := (↑C.u⁻¹ : RatFunc k) ^ 2
  let b := (↑C.u : RatFunc k) ^ 2
  let w := placeValuation v
  let bound (c d : RatFunc k) : ℝ :=
    ((WithZero.log (max (max (w c) (w d)) 1) : ℤ) : ℝ)
  have hab : b * a = 1 := by
    dsimp [a, b]
    rw [Units.val_inv_eq_inv_val, ← mul_pow, mul_inv_cancel₀ C.u.ne_zero, one_pow]
  refine ⟨max (bound a (-(a * C.r))) (bound b C.r), ?_, fun x => ?_⟩
  · have h := affine_localPoleDegree_le v a (-(a * C.r)) 0
    rw [localPoleDegree_zero, zero_add] at h
    exact (localPoleDegree_nonneg _ _).trans (h.trans (le_max_left _ _))
  · have h₁ := affine_localPoleDegree_le v a (-(a * C.r)) x
    have h₂ := affine_localPoleDegree_le v b C.r (changeX C x)
    have hl : changeX C x = a * x + -(a * C.r) := by
      change a * (x - C.r) = a * x + -(a * C.r)
      rw [mul_sub, sub_eq_add_neg]
    have hr : b * changeX C x + C.r = x := by
      change b * (a * (x - C.r)) + C.r = x
      rw [← mul_assoc, hab, one_mul, sub_add_cancel]
    rw [← hl] at h₁
    rw [hr] at h₂
    apply abs_le.2
    constructor
    · have hn : bound b C.r ≤ max (bound a (-(a * C.r))) (bound b C.r) := le_max_right _ _
      change _ ≤ _ + bound b C.r at h₂
      linarith
    · have hn : bound a (-(a * C.r)) ≤ max (bound a (-(a * C.r))) (bound b C.r) :=
        le_max_left _ _
      change _ ≤ _ + bound a (-(a * C.r)) at h₁
      linarith

private theorem log_valuation_scale {k : Type u} [Field k] (v : Place k)
    (a : (RatFunc k)ˣ) (j : ℕ) {x : RatFunc k} (hx : x ≠ 0) :
    ((WithZero.log (placeValuation v ((↑a⁻¹ : RatFunc k) ^ j * x)) : ℤ) : ℝ) =
      ((WithZero.log (placeValuation v x) : ℤ) : ℝ) -
        (j : ℝ) * ((WithZero.log (placeValuation v (a : RatFunc k)) : ℤ) : ℝ) := by
  have ha := (map_ne_zero (placeValuation v)).2 a.ne_zero
  have hb := (map_ne_zero (placeValuation v)).2 hx
  rw [map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀,
    WithZero.log_mul (pow_ne_zero _ (inv_ne_zero ha)) hb, WithZero.log_pow,
    WithZero.log_inv, nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_neg]
  ring

private theorem log_duplication_max_div {k : Type u} [Field k] (v : Place k)
    (a b : RatFunc k) (hb : b ≠ 0) :
    ((WithZero.log (max (placeValuation v a) (placeValuation v b)) : ℤ) : ℝ) =
      localPoleDegree v (a / b) + ((WithZero.log (placeValuation v b) : ℤ) : ℝ) := by
  let w := placeValuation v
  have hb' : w b ≠ 0 := (map_ne_zero w).2 hb
  have hm : max (w a) (w b) ≠ 0 := ((zero_lt_iff.mpr hb').trans_le (le_max_right _ _)).ne'
  have he : max (w a / w b) 1 = max (w a) (w b) / w b := by
    conv_lhs => rw [← div_self hb']
    simp only [div_eq_mul_inv, max_mul_mul_right]
  change _ = ((WithZero.log (max (w (a / b)) 1) : ℤ) : ℝ) + _
  rw [map_div₀, he, WithZero.log_div hm hb', Int.cast_sub]
  ring

private noncomputable def changedPointDefect {k : Type u} [Field k]
    (v : Place k) (E : WeierstrassCurve (RatFunc k))
    (C : WeierstrassCurve.VariableChange (RatFunc k)) (Q : E.toAffine.Point) : ℝ :=
  match Q with
  | .zero => 0
  | .some x _ _ => localDuplicationDefect v (C • E) (changeX C x)

private noncomputable def changedPointPole {k : Type u} [Field k]
    (v : Place k) (E : WeierstrassCurve (RatFunc k))
    (C : WeierstrassCurve.VariableChange (RatFunc k)) (Q : E.toAffine.Point) : ℝ :=
  match Q with
  | .zero => -2 * ((WithZero.log (placeValuation v (C.u : RatFunc k)) : ℤ) : ℝ)
  | .some x _ _ => localPoleDegree v (changeX C x)

private theorem change_pointDefect_sub {k : Type u} [Field k]
    (v : Place k) (E : WeierstrassCurve (RatFunc k))
    (C : WeierstrassCurve.VariableChange (RatFunc k)) (Q : E.toAffine.Point) :
    changedPointDefect v E C Q - pointDuplicationDefect v E Q =
      4 * (changedPointPole v E C Q - pointPoleDegree v Q) -
      (changedPointPole v E C ((2 : ℕ) • Q) - pointPoleDegree v ((2 : ℕ) • Q)) +
      6 * ((WithZero.log (placeValuation v (C.u : RatFunc k)) : ℤ) : ℝ) := by
  cases Q with
  | zero =>
    have hz : (2 : ℕ) • (WeierstrassCurve.Affine.Point.zero : E.toAffine.Point) = .zero :=
      nsmul_zero _
    simp only [hz, changedPointDefect, pointDuplicationDefect, changedPointPole,
      pointPoleDegree, affineX, localPoleDegree_zero]
    ring
  | some x y h =>
    let Q : E.toAffine.Point := .some x y h
    let a := duplicationNumerator E x
    let b := duplicationDenominator E x
    let a' := duplicationNumerator (C • E) (changeX C x)
    let b' := duplicationDenominator (C • E) (changeX C x)
    have ha' : a' = (↑C.u⁻¹ : RatFunc k) ^ 8 * (a - C.r * b) :=
      change_duplication_numerator E C x
    have hb' : b' = (↑C.u⁻¹ : RatFunc k) ^ 6 * b :=
      change_duplication_denominator E C x
    let w := placeValuation v
    change 4 * localPoleDegree v (changeX C x) -
        ((WithZero.log (max (w a') (w b')) : ℤ) : ℝ) -
        (4 * localPoleDegree v x - ((WithZero.log (max (w a) (w b)) : ℤ) : ℝ)) =
      4 * (localPoleDegree v (changeX C x) - localPoleDegree v x) -
      (changedPointPole v E C ((2 : ℕ) • Q) - pointPoleDegree v ((2 : ℕ) • Q)) + _
    cases hQ : (2 : ℕ) • Q with
    | zero =>
      have hb : b = 0 := duplicationDenominator_eq_zero_of_double_eq_zero hQ
      have ha : a ≠ 0 := (duplication_nonsingular h).resolve_right (not_not_intro hb)
      rw [hb] at ha' hb'
      rw [mul_zero, sub_zero] at ha'
      rw [mul_zero] at hb'
      rw [hb', hb, map_zero, max_eq_left zero_le, max_eq_left zero_le, ha',
        log_valuation_scale v C.u 8 ha]
      simp only [changedPointPole, pointPoleDegree, affineX, localPoleDegree_zero]
      ring
    | some x₂ y₂ h₂ =>
      have hb : b ≠ 0 := duplicationDenominator_ne_zero
        (hQ ▸ WeierstrassCurve.Affine.Point.some_ne_zero h₂)
      have hb₀' : b' ≠ 0 := hb' ▸ mul_ne_zero (pow_ne_zero _ (C.u⁻¹).ne_zero) hb
      have hx₂ : x₂ = a / b := duplication_x hQ
      have hx₂' : changeX C x₂ = a' / b' := by
        rw [hx₂, ha', hb', changeX]
        have hu := (C.u⁻¹).ne_zero
        field_simp
        <;> ring
      rw [log_duplication_max_div v a b hb, log_duplication_max_div v a' b' hb₀',
        ← hx₂, ← hx₂', hb', log_valuation_scale v C.u 6 hb]
      simp only [changedPointPole, pointPoleDegree, affineX]
      ring

private noncomputable def changedLocalHeight {k : Type u} [Field k]
    (v : Place k) (E : WeierstrassCurve (RatFunc k))
    (C : WeierstrassCurve.VariableChange (RatFunc k)) (Q : E.toAffine.Point) : ℝ :=
  changedPointPole v E C Q / 2 -
    (∑' n : ℕ, changedPointDefect v E C ((2 ^ n : ℕ) • Q) / (2 * (4 : ℝ) ^ (n + 1))) -
    ((WithZero.log (placeValuation v (C • E).Δ) : ℤ) : ℝ) / 12

private theorem changedLocalHeight_eq {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (C : WeierstrassCurve.VariableChange (RatFunc k)) (Q : E.toAffine.Point) :
    changedLocalHeight v E C Q = normalizedLocalHeight v E Q := by
  let L : ℝ := ((WithZero.log (placeValuation v (C.u : RatFunc k)) : ℤ) : ℝ)
  let q (n : ℕ) := (2 ^ n : ℕ) • Q
  let a (n : ℕ) := changedPointPole v E C (q n) - pointPoleDegree v (q n) + 2 * L
  let e (n : ℕ) := pointDuplicationDefect v E (q n)
  let f (n : ℕ) := changedPointDefect v E C (q n)
  let d (n : ℕ) := 2 * (4 : ℝ) ^ (n + 1)
  obtain ⟨A, hA₀, hA⟩ := change_localPoleDegree_bounded v C
  obtain ⟨B, hB₀, hB⟩ := pointDuplicationDefect_bounded v E
  obtain ⟨F, hF₀, hF⟩ := localDuplicationDefect_bounded v (C • E)
  have hb (R : E.toAffine.Point) : |changedPointDefect v E C R| ≤ F := by
    cases R with
    | zero => simpa [changedPointDefect] using hF₀
    | some x y h => exact hF _
  have hbounded (n : ℕ) : |a n| ≤ A + |2 * L| := by
    change |changedPointPole v E C (q n) - pointPoleDegree v (q n) + 2 * L| ≤ _
    cases q n with
    | zero =>
      change |-2 * L - localPoleDegree v 0 + 2 * L| ≤ _
      rw [localPoleDegree_zero, sub_zero]
      rw [show -2 * L + 2 * L = 0 by ring, abs_zero]
      exact add_nonneg hA₀ (abs_nonneg _)
    | some x y h =>
      exact (abs_add_le _ _).trans (add_le_add (hA x) le_rfl)
  have hrec (n : ℕ) : a (n + 1) = 4 * a n - (f n - e n) := by
    have h := change_pointDefect_sub v E C (q n)
    have hq : q (n + 1) = (2 : ℕ) • q n := by simp [q, pow_succ, mul_nsmul]
    dsimp only [a, f, e]
    rw [hq]
    change _ = _ - _ + 6 * L at h
    linarith
  have hfe (n : ℕ) : |f n - e n| ≤ F + B :=
    (abs_sub _ _).trans (add_le_add (hb (q n)) (hB (q n)))
  have ht := doublingNormalized_tendsto hrec hfe
  have hzero : Filter.Tendsto (fun n => a n / (2 * (4 : ℝ) ^ n)) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun n => ((A + |2 * L|) / 2) * ((4 : ℝ)⁻¹) ^ n)
    · intro n
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (4 : ℝ) ^ n)]
      calc
        |a n| / (2 * (4 : ℝ) ^ n) ≤ (A + |2 * L|) / (2 * (4 : ℝ) ^ n) :=
          div_le_div_of_nonneg_right (hbounded n) (by positivity)
        _ = _ := by rw [inv_pow]; ring
    · simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (4 : ℝ)⁻¹)
          (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul ((A + |2 * L|) / 2)
  have hsum : a 0 / 2 - ∑' n, (f n - e n) / d n = 0 := tendsto_nhds_unique ht hzero
  have hf : Summable (fun n => f n / d n) :=
    summable_defect_series (fun n => hb (q n))
  have he : Summable (fun n => e n / d n) :=
    summable_defect_series (fun n => hB (q n))
  simp_rw [sub_div] at hsum
  rw [hf.tsum_sub he] at hsum
  have hq : q 0 = Q := by simp [q]
  have ha : a 0 = changedPointPole v E C Q - pointPoleDegree v Q + 2 * L := by
    dsimp only [a]
    rw [hq]
  have hs : ((WithZero.log (placeValuation v (C • E).Δ) : ℤ) : ℝ) =
      ((WithZero.log (placeValuation v E.Δ) : ℤ) : ℝ) - 12 * L := by
    rw [WeierstrassCurve.variableChange_Δ, log_valuation_scale v C.u 12 E.isUnit_Δ.ne_zero]
    rfl
  rw [ha] at hsum
  change changedPointPole v E C Q / 2 - (∑' n, f n / d n) -
      ((WithZero.log (placeValuation v (C • E).Δ) : ℤ) : ℝ) / 12 =
    pointPoleDegree v Q / 2 - (∑' n, e n / d n) -
      ((WithZero.log (placeValuation v E.Δ) : ℤ) : ℝ) / 12
  rw [hs]
  linarith

end OMA.S_mo_169116

namespace OMA.S_mo_169116

open scoped Classical BigOperators
open Filter

universe u

private noncomputable def ratHeight {k : Type u} [Field k] (x : RatFunc k) : ℝ :=
  (max x.num.natDegree x.denom.natDegree : ℕ)

private theorem ratHeight_nonneg {k : Type u} [Field k] (x : RatFunc k) :
    0 ≤ ratHeight x := Nat.cast_nonneg _

private theorem ratHeight_add_le {k : Type u} [Field k] (x y : RatFunc k) :
    ratHeight (x + y) ≤ ratHeight x + ratHeight y := by
  have hx := ratFunc_height_hasSum x
  have hy := ratFunc_height_hasSum y
  have hz := ratFunc_height_hasSum (x + y)
  rw [show ratHeight _ = _ from hz.tsum_eq.symm,
    show ratHeight x + ratHeight y = _ from (hx.add hy).tsum_eq.symm]
  apply hz.summable.tsum_le_tsum _ (hx.add hy).summable
  intro v
  simp only [Pi.add_apply, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let w := placeValuation v
  let a := max (w x) 1
  let b := max (w y) 1
  have ha : 1 ≤ a := le_max_right _ _
  have hb : 1 ≤ b := le_max_right _ _
  have h1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have h2 : max (w (x + y)) 1 ≤ a * b := by
    apply max_le _ h1
    exact w.map_add_le ((le_max_left _ _).trans (le_mul_of_one_le_right' hb))
      ((le_max_left _ _).trans (le_mul_of_one_le_left' ha))
  have ha₀ := (zero_lt_one.trans_le ha).ne'
  have hb₀ := (zero_lt_one.trans_le hb).ne'
  have h3 := (WithZero.log_le_log ((zero_lt_one.trans_le (le_max_right _ _)).ne' : max (w (x + y)) 1 ≠ 0)
    (mul_ne_zero ha₀ hb₀)).2 h2
  rw [WithZero.log_mul ha₀ hb₀] at h3
  unfold localPoleDegree
  exact_mod_cast h3

private theorem ratHeight_mul_le {k : Type u} [Field k] (x y : RatFunc k) :
    ratHeight (x * y) ≤ ratHeight x + ratHeight y := by
  have hx := ratFunc_height_hasSum x
  have hy := ratFunc_height_hasSum y
  have hz := ratFunc_height_hasSum (x * y)
  rw [show ratHeight _ = _ from hz.tsum_eq.symm,
    show ratHeight x + ratHeight y = _ from (hx.add hy).tsum_eq.symm]
  apply hz.summable.tsum_le_tsum _ (hx.add hy).summable
  intro v
  simp only [Pi.add_apply, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let w := placeValuation v
  let a := max (w x) 1
  let b := max (w y) 1
  have ha : 1 ≤ a := le_max_right _ _
  have hb : 1 ≤ b := le_max_right _ _
  have h2 : max (w (x * y)) 1 ≤ a * b := by
    rw [map_mul]
    exact max_le (mul_le_mul' (le_max_left _ _) (le_max_left _ _))
      (one_le_mul_of_one_le_of_one_le ha hb)
  have ha₀ := (zero_lt_one.trans_le ha).ne'
  have hb₀ := (zero_lt_one.trans_le hb).ne'
  have h3 := (WithZero.log_le_log ((zero_lt_one.trans_le (le_max_right _ _)).ne' : max (w (x * y)) 1 ≠ 0)
    (mul_ne_zero ha₀ hb₀)).2 h2
  rw [WithZero.log_mul ha₀ hb₀] at h3
  unfold localPoleDegree
  exact_mod_cast h3

private theorem ratHeight_neg {k : Type u} [Field k] (x : RatFunc k) :
    ratHeight (-x) = ratHeight x := by
  apply (ratFunc_height_hasSum (-x)).unique
  apply (ratFunc_height_hasSum x).congr_fun
  intro v
  simp [localPoleDegree]

private theorem ratHeight_sub_le {k : Type u} [Field k] (x y : RatFunc k) :
    ratHeight (x - y) ≤ ratHeight x + ratHeight y := by
  simpa only [sub_eq_add_neg, ratHeight_neg] using ratHeight_add_le x (-y)

private theorem ratHeight_inv {k : Type u} [Field k] (x : RatFunc k) :
    ratHeight x⁻¹ = ratHeight x := by
  by_cases hx : x = 0
  · simp [hx]
  apply (ratFunc_height_hasSum x⁻¹).unique
  have h := (ratFunc_height_hasSum x).sub (ratFunc_product_formula hx)
  rw [sub_zero] at h
  refine h.congr_fun fun v => ?_
  have hlog := log_duplication_max_div v (1 : RatFunc k) x hx
  rw [one_div, map_one, max_comm] at hlog
  simp only [Pi.sub_apply, localPoleDegree] at hlog ⊢
  rw [← mul_sub]
  congr 1
  linarith

private theorem ratHeight_div_le {k : Type u} [Field k] (x y : RatFunc k) :
    ratHeight (x / y) ≤ ratHeight x + ratHeight y := by
  simpa only [div_eq_mul_inv, ratHeight_inv] using ratHeight_mul_le x y⁻¹

private theorem ratHeight_pow {k : Type u} [Field k] (x : RatFunc k) (n : ℕ) :
    ratHeight (x ^ n) = n * ratHeight x := by
  apply (ratFunc_height_hasSum (x ^ n)).unique
  refine ((ratFunc_height_hasSum x).mul_left (n : ℝ)).congr_fun fun v => ?_
  have he : max (placeValuation v x ^ n) 1 = max (placeValuation v x) 1 ^ n := by
    rcases le_total (placeValuation v x) 1 with h | h
    · rw [max_eq_right h, one_pow, max_eq_right]
      simpa using (pow_le_pow_left' h n)
    · rw [max_eq_left h, max_eq_left]
      exact one_le_pow₀ h
  simp only [localPoleDegree, map_pow, he, WithZero.log_pow, nsmul_eq_mul, Int.cast_mul,
    Int.cast_natCast]
  ring

private noncomputable def coeffHeight {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) : ℝ :=
  ratHeight E.a₁ + ratHeight E.a₂ + ratHeight E.a₃ + ratHeight E.a₄ + ratHeight E.a₆

private theorem coeffHeight_nonneg {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) : 0 ≤ coeffHeight E := by
  unfold coeffHeight
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (ratHeight_nonneg _) (ratHeight_nonneg _))
    (ratHeight_nonneg _)) (ratHeight_nonneg _)) (ratHeight_nonneg _)

private theorem ratHeight_y_le {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) {x y : RatFunc k} (h : E.toAffine.Equation x y) :
    ratHeight y ≤ 7 * ratHeight x + coeffHeight E := by
  have he := (E.toAffine.equation_iff x y).mp h
  have hy : y ^ 2 = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ -
      (E.a₁ * x + E.a₃) * y := by linear_combination he
  have htotal := ratHeight_sub_le
    (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) ((E.a₁ * x + E.a₃) * y)
  rw [← hy, ratHeight_pow] at htotal
  have h₁ := ratHeight_add_le (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x) E.a₆
  have h₂ := ratHeight_add_le (x ^ 3 + E.a₂ * x ^ 2) (E.a₄ * x)
  have h₃ := ratHeight_add_le (x ^ 3) (E.a₂ * x ^ 2)
  have h₄ := ratHeight_mul_le E.a₂ (x ^ 2)
  have h₅ := ratHeight_mul_le E.a₄ x
  have h₆ := ratHeight_mul_le (E.a₁ * x + E.a₃) y
  have h₇ := ratHeight_add_le (E.a₁ * x) E.a₃
  have h₈ := ratHeight_mul_le E.a₁ x
  rw [ratHeight_pow] at h₃ h₄
  unfold coeffHeight
  push_cast at htotal h₃ h₄
  linarith

private theorem xHeight_add_of_X_ne {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) {x y x' y' : RatFunc k}
    {h : E.toAffine.Nonsingular x y} {h' : E.toAffine.Nonsingular x' y'} (hx : x ≠ x') :
    xHeight ((.some x y h : E.toAffine.Point) + .some x' y' h') ≤
      25 * (ratHeight x + ratHeight x') + 7 * coeffHeight E := by
  let s := E.toAffine.slope x x' y y'
  change xHeight ((WeierstrassCurve.Affine.Point.some x y h) + .some x' y' h') ≤ _
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  change ratHeight (s ^ 2 + E.a₁ * s - E.a₂ - x - x') ≤ _
  have hs : ratHeight s ≤ 8 * (ratHeight x + ratHeight x') + 2 * coeffHeight E := by
    change ratHeight (E.toAffine.slope x x' y y') ≤ _
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    have h₁ := ratHeight_div_le (y - y') (x - x')
    have h₂ := ratHeight_sub_le y y'
    have h₃ := ratHeight_sub_le x x'
    have h₄ := ratHeight_y_le E h.1
    have h₅ := ratHeight_y_le E h'.1
    linarith
  have h₁ := ratHeight_sub_le (s ^ 2 + E.a₁ * s - E.a₂ - x) x'
  have h₂ := ratHeight_sub_le (s ^ 2 + E.a₁ * s - E.a₂) x
  have h₃ := ratHeight_sub_le (s ^ 2 + E.a₁ * s) E.a₂
  have h₄ := ratHeight_add_le (s ^ 2) (E.a₁ * s)
  have h₅ := ratHeight_mul_le E.a₁ s
  have h₆ : ratHeight E.a₁ + ratHeight E.a₂ ≤ coeffHeight E := by
    unfold coeffHeight
    linarith [ratHeight_nonneg E.a₃, ratHeight_nonneg E.a₄, ratHeight_nonneg E.a₆]
  rw [ratHeight_pow] at h₄
  push_cast at h₄
  linarith

private theorem xHeight_nonneg {k : Type u} [Field k]
    {E : WeierstrassCurve (RatFunc k)} (P : E.toAffine.Point) : 0 ≤ xHeight P := by
  cases P with
  | zero => exact le_rfl
  | some x y h => exact ratHeight_nonneg x

private theorem xHeight_doubling_bounded {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P : E.toAffine.Point,
      |4 * xHeight P - xHeight ((2 : ℕ) • P)| ≤ B := by
  obtain ⟨B, hB⟩ := globalDuplicationDefect_bounded E
  have hB₀ := (abs_nonneg _).trans (hB 0)
  refine ⟨B, hB₀, fun P => ?_⟩
  cases P with
  | zero =>
    change |4 * xHeight (0 : E.toAffine.Point) - xHeight ((2 : ℕ) • (0 : E.toAffine.Point))| ≤ _
    rw [nsmul_zero]
    simpa [xHeight] using hB₀
  | some x y h =>
    have he := (pointDuplicationDefect_hasSum E (.some x y h)).unique
      (globalDuplicationDefect_hasSum E x)
    rw [he]
    exact hB x

private theorem canonicalHeight_tendsto {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] (P : E.toAffine.Point) :
    Tendsto (fun n : ℕ => xHeight ((2 ^ n : ℕ) • P) / (2 * (4 : ℝ) ^ n)) atTop
      (nhds (canonicalHeight P)) := by
  obtain ⟨B, hB₀, hB⟩ := xHeight_doubling_bounded E
  let a (n : ℕ) := xHeight ((2 ^ n : ℕ) • P)
  let e (n : ℕ) := 4 * a n - a (n + 1)
  have hrec (n : ℕ) : a (n + 1) = 4 * a n - e n := by dsimp [e]; ring
  have he (n : ℕ) : |e n| ≤ B := by
    dsimp only [e, a]
    rw [pow_succ, mul_nsmul]
    exact hB _
  have ht := doublingNormalized_tendsto hrec he
  change Tendsto _ _ (nhds (limUnder atTop fun n => a n / (2 * (4 : ℝ) ^ n)))
  rw [ht.limUnder_eq]
  exact ht

private theorem canonicalHeight_nonneg {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] (P : E.toAffine.Point) :
    0 ≤ canonicalHeight P :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (canonicalHeight_tendsto E P)
    fun _ => div_nonneg (xHeight_nonneg _) (by positivity)

private theorem xHeight_add_bounded {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    ∃ C : ℝ, ∀ P Q : E.toAffine.Point,
      xHeight (P + Q) ≤ 25 * (xHeight P + xHeight Q) + C := by
  obtain ⟨B, hB₀, hB⟩ := xHeight_doubling_bounded E
  let C := 7 * coeffHeight E + B
  have hC : 0 ≤ C := by dsimp [C]; linarith [coeffHeight_nonneg E]
  refine ⟨C, fun P Q => ?_⟩
  by_cases hP : P = 0
  · rw [hP, zero_add]
    change xHeight Q ≤ 25 * (0 + xHeight Q) + C
    linarith [xHeight_nonneg Q]
  by_cases hQ : Q = 0
  · rw [hQ, add_zero]
    change xHeight P ≤ 25 * (xHeight P + 0) + C
    linarith [xHeight_nonneg P]
  obtain - | ⟨x, y, h⟩ := P
  · exact (hP rfl).elim
  obtain - | ⟨x', y', h'⟩ := Q
  · exact (hQ rfl).elim
  by_cases hx : x = x'
  · rcases (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h) (h₂ := h')).mp hx with he | he
    · rw [← he, ← two_nsmul]
      have hb := (abs_le.mp (hB (.some x y h))).1
      dsimp only [C]
      linarith [xHeight_nonneg (.some x y h), coeffHeight_nonneg E]
    · rw [he, neg_add_cancel]
      change 0 ≤ 25 * (xHeight (-.some x' y' h') + xHeight (.some x' y' h')) + C
      exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg (xHeight_nonneg _) (xHeight_nonneg _))) hC
  · have hh := xHeight_add_of_X_ne E (h := h) (h' := h') hx
    change _ ≤ 25 * (ratHeight x + ratHeight x') + C
    dsimp only [C]
    linarith

private theorem canonicalHeight_add_le {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] (P Q : E.toAffine.Point) :
    canonicalHeight (P + Q) ≤ 25 * (canonicalHeight P + canonicalHeight Q) := by
  obtain ⟨C, hC⟩ := xHeight_add_bounded E
  have ht0 : Tendsto (fun n : ℕ => C / (2 * (4 : ℝ) ^ n)) atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (4 : ℝ)⁻¹)
      (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul (C / 2)
    simp only [mul_zero] at h
    convert h using 1
    ext n
    rw [inv_pow]
    ring
  have ht := (((canonicalHeight_tendsto E P).add (canonicalHeight_tendsto E Q)).const_mul 25).add ht0
  rw [add_zero] at ht
  apply le_of_tendsto_of_tendsto' (canonicalHeight_tendsto E (P + Q)) ht
  intro n
  rw [nsmul_add]
  have hn : 0 < 2 * (4 : ℝ) ^ n := by positivity
  have hh := div_le_div_of_nonneg_right (hC ((2 ^ n : ℕ) • P) ((2 ^ n : ℕ) • Q)) hn.le
  simp only [add_div, mul_div_assoc] at hh
  convert hh using 1 <;> ring

private theorem canonicalHeight_nsmul_upper {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] (P : E.toAffine.Point) (n : ℕ) :
    canonicalHeight (n • P) ≤ (50 : ℝ) ^ n * canonicalHeight P := by
  have hP := canonicalHeight_nonneg E P
  induction n with
  | zero =>
    have hz : canonicalHeight (0 : E.toAffine.Point) = 0 := by
      apply tendsto_nhds_unique (canonicalHeight_tendsto E 0)
      simp only [nsmul_zero, xHeight, zero_div]
      exact tendsto_const_nhds
    simpa only [zero_nsmul, pow_zero, one_mul, hz] using hP
  | succ n ih =>
    rw [succ_nsmul]
    calc
      canonicalHeight (n • P + P) ≤ 25 * (canonicalHeight (n • P) + canonicalHeight P) :=
        canonicalHeight_add_le E _ _
      _ ≤ 25 * ((50 : ℝ) ^ n * canonicalHeight P + (50 : ℝ) ^ n * canonicalHeight P) := by
        gcongr
        exact le_mul_of_one_le_left hP (one_le_pow₀ (by norm_num))
      _ = _ := by rw [pow_succ]; ring

end OMA.S_mo_169116


namespace OMA.S_mo_169116

open scoped Classical BigOperators

universe u

private theorem changedPointDefect_minimal_bounds {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (C : WeierstrassCurve.VariableChange (RatFunc k))
    (hC : minimalModel v E = C • E) (Q : E.toAffine.Point) :
    0 ≤ changedPointDefect v E C Q ∧ changedPointDefect v E C Q ≤ (discOrder v E : ℝ) := by
  cases Q with
  | zero => exact ⟨le_rfl, Nat.cast_nonneg _⟩
  | some x y h =>
    have hI : integralAt v (C • E) := hC ▸ (minimalModel_spec v E).2.1
    have h := localDuplicationDefect_bounds v hI (changeX C x)
    have hd : (discOrder v E : ℝ) =
        -((WithZero.log (placeValuation v (C • E).Δ) : ℤ) : ℝ) := by
      exact_mod_cast (hC ▸ discOrder_cast v E)
    rw [hd]
    exact h

private theorem minimalLocalHeight_formula {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (C : WeierstrassCurve.VariableChange (RatFunc k)) (hC : minimalModel v E = C • E)
    {x y : RatFunc k} {h : E.toAffine.Nonsingular x y} :
    normalizedLocalHeight v E (.some x y h) =
      localPoleDegree v (changeX C x) / 2 + (discOrder v E : ℝ) / 12 -
        ∑' n : ℕ, changedPointDefect v E C
          ((2 ^ n : ℕ) • (WeierstrassCurve.Affine.Point.some x y h)) /
            (2 * (4 : ℝ) ^ (n + 1)) := by
  rw [← changedLocalHeight_eq v E C]
  have hd : (discOrder v E : ℝ) =
      -((WithZero.log (placeValuation v (C • E).Δ) : ℤ) : ℝ) := by
    exact_mod_cast (hC ▸ discOrder_cast v E)
  rw [hd]
  unfold changedLocalHeight changedPointPole
  ring

private theorem normalizedLocalHeight_lower {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (Q : E.toAffine.Point) (hQ : Q ≠ 0) :
    -(discOrder v E : ℝ) / 12 ≤ normalizedLocalHeight v E Q := by
  obtain ⟨C, hC⟩ := (minimalModel_spec v E).1
  cases Q with
  | zero => exact (hQ rfl).elim
  | some x y h =>
    rw [minimalLocalHeight_formula v E C hC]
    let d : ℝ := discOrder v E
    let q (n : ℕ) := (2 ^ n : ℕ) • WeierstrassCurve.Affine.Point.some x y h
    let b (n : ℕ) := changedPointDefect v E C (q n) / (2 * (4 : ℝ) ^ (n + 1))
    have hb (n : ℕ) := changedPointDefect_minimal_bounds v E C hC (q n)
    have hsb : Summable b :=
      summable_defect_series fun n => abs_of_nonneg (hb n).1 ▸ (hb n).2
    have hg : HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ n) (1 / (1 - 1 / 4)) := by
      rw [one_div (1 - 1 / 4 : ℝ)]
      exact hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsg : HasSum (fun n : ℕ => d / (2 * (4 : ℝ) ^ (n + 1))) (d / 6) := by
      have hh := hg.mul_left (d / 8)
      have he : d / 8 * (1 / (1 - 1 / 4) : ℝ) = d / 6 := by ring
      rw [he] at hh
      refine hh.congr_fun fun n => ?_
      rw [pow_succ, one_div, inv_pow]
      ring
    have hbound : ∑' n, b n ≤ d / 6 := by
      rw [← hsg.tsum_eq]
      exact hsb.tsum_le_tsum
        (fun n => div_le_div_of_nonneg_right (hb n).2 (by positivity)) hsg.summable
    change -d / 12 ≤ localPoleDegree v (changeX C x) / 2 + d / 12 - ∑' n, b n
    linarith [localPoleDegree_nonneg v (changeX C x)]

private theorem normalizedLocalHeight_of_zeroDefect {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (C : WeierstrassCurve.VariableChange (RatFunc k)) (hC : minimalModel v E = C • E)
    (Q : E.toAffine.Point) (hQ : Q ≠ 0)
    (hzero : ∀ n : ℕ, changedPointDefect v E C ((2 ^ n : ℕ) • Q) = 0) :
    (discOrder v E : ℝ) / 12 ≤ normalizedLocalHeight v E Q := by
  cases Q with
  | zero => exact (hQ rfl).elim
  | some x y h =>
    rw [minimalLocalHeight_formula v E C hC]
    simp_rw [hzero, zero_div, tsum_zero, sub_zero]
    linarith [localPoleDegree_nonneg v (changeX C x)]

private theorem normalizedLocalHeight_of_good {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] (hd : discOrder v E = 0)
    (Q : E.toAffine.Point) (hQ : Q ≠ 0) :
    (discOrder v E : ℝ) / 12 ≤ normalizedLocalHeight v E Q :=
  (by simpa only [hd, Nat.cast_zero, neg_zero] using normalizedLocalHeight_lower v E Q hQ)

end OMA.S_mo_169116


namespace OMA.S_mo_169116

open scoped Classical
open WeierstrassCurve

private theorem map_duplicationNumerator {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (V : WeierstrassCurve R) (x : R) :
    f (duplicationNumerator V x) = duplicationNumerator (V.map f) (f x) := by
  simp [duplicationNumerator, map_ofNat, map_b₄, map_b₆, map_b₈]

private theorem map_duplicationDenominator {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (V : WeierstrassCurve R) (x : R) :
    f (duplicationDenominator V x) = duplicationDenominator (V.map f) (f x) := by
  simp [duplicationDenominator, map_ofNat, map_b₂, map_b₄, map_b₆]

private theorem map_tangentNumerator {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (V : WeierstrassCurve R) (x y : R) :
    f (tangentNumerator V x y) = tangentNumerator (V.map f) (f x) (f y) := by
  simp [tangentNumerator, map_ofNat]

private theorem map_tangentDenominator {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (V : WeierstrassCurve R) (x y : R) :
    f (tangentDenominator V x y) = tangentDenominator (V.map f) (f x) (f y) := by
  simp [tangentDenominator, map_ofNat]

private theorem residue_ne_zero_iff_valuation_eq_one {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (a : w.valuationSubring) :
    IsLocalRing.residue _ a ≠ 0 ↔ w (a : K) = 1 := by
  rw [ne_eq, IsLocalRing.residue_eq_zero_iff, w.mem_maximalIdeal_iff, not_lt]
  exact ⟨fun h => le_antisymm a.property h, fun h => h.ge⟩

private def smoothReductionAt {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (V : WeierstrassCurve w.valuationSubring) :
    ((V.map (algebraMap _ K)).toAffine.Point) → Prop
  | .zero => True
  | .some x y _ => 1 < w x ∨
      ∃ a b : w.valuationSubring, (a : K) = x ∧ (b : K) = y ∧
        (V.map (IsLocalRing.residue _)).toAffine.Nonsingular
          (IsLocalRing.residue _ a) (IsLocalRing.residue _ b)

private theorem smooth_affine_duplication_pair {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (V : WeierstrassCurve w.valuationSubring) (a b : w.valuationSubring)
    (h : (V.map (IsLocalRing.residue _)).toAffine.Nonsingular
      (IsLocalRing.residue _ a) (IsLocalRing.residue _ b)) :
    max (w (duplicationNumerator (V.map (algebraMap _ K)) (a : K)))
      (w (duplicationDenominator (V.map (algebraMap _ K)) (a : K))) = 1 := by
  let ι : w.valuationSubring →+* K := algebraMap _ K
  change max (w (duplicationNumerator (V.map ι) (ι a)))
    (w (duplicationDenominator (V.map ι) (ι a))) = 1
  rw [← map_duplicationNumerator, ← map_duplicationDenominator]
  apply le_antisymm (max_le (duplicationNumerator V a).property (duplicationDenominator V a).property)
  rcases duplication_nonsingular h with hn | hd
  · rw [← map_duplicationNumerator] at hn
    exact le_max_of_le_left ((residue_ne_zero_iff_valuation_eq_one w _).1 hn).ge
  · rw [← map_duplicationDenominator] at hd
    exact le_max_of_le_right ((residue_ne_zero_iff_valuation_eq_one w _).1 hd).ge

private theorem tangentDenominator_eq_sub_negY {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (x y : R) :
    tangentDenominator W x y = y - W.toAffine.negY x y := by
  unfold tangentDenominator Affine.negY
  ring

set_option maxHeartbeats 500000 in
private theorem smoothReductionAt_duplication {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (V : WeierstrassCurve w.valuationSubring)
    (Q : (V.map (algebraMap _ K)).toAffine.Point)
    (hQ : smoothReductionAt w V Q) :
    smoothReductionAt w V ((2 : ℕ) • Q) := by
  let A := w.valuationSubring
  let ι : A →+* K := algebraMap _ _
  let f : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue _
  let W := V.map ι
  let Wbar := V.map f
  cases Q with
  | zero =>
    change smoothReductionAt w V ((2 : ℕ) • (0 : W.toAffine.Point))
    rw [nsmul_zero]
    trivial
  | some x y h =>
    change W.toAffine.Nonsingular x y at h
    rcases hQ with hp | ⟨a, b, ha, hb, hs⟩
    · obtain ⟨hΦ, hΨ⟩ := valuation_duplication_of_pole w W
        (show W.IsIntegral A from ⟨⟨V, rfl⟩⟩) x hp
      cases h₂ : (2 : ℕ) • (Affine.Point.some x y h) with
      | zero => trivial
      | some x' y' h' =>
        apply Or.inl
        change 1 < w x'
        rw [duplication_x h₂, map_div₀, hΦ]
        have hd := duplicationDenominator_ne_zero (h₂ ▸ Affine.Point.some_ne_zero h')
        exact (one_lt_div₀ (zero_lt_iff.mpr ((map_ne_zero w).2 hd))).2 hΨ
    · change Wbar.toAffine.Nonsingular (f a) (f b) at hs
      change ι a = x at ha
      change ι b = y at hb
      subst x
      subst y
      let t := tangentDenominator V a b
      by_cases ht : f t = 0
      · have hval := (w.mem_maximalIdeal_iff).1 ((IsLocalRing.residue_eq_zero_iff t).1 ht)
        have hΨ : w (duplicationDenominator W (ι a)) < 1 := by
          rw [duplicationDenominator_eq h.1, map_pow, ← map_tangentDenominator]
          exact pow_lt_one₀ zero_le hval (by decide)
        have hmax := smooth_affine_duplication_pair w V a b hs
        have hΦ : w (duplicationNumerator W (ι a)) = 1 := by
          rcases max_cases (w (duplicationNumerator W (ι a))) (w (duplicationDenominator W (ι a))) with
            ⟨hmax', _⟩ | ⟨hmax', _⟩
          · exact hmax'.symm.trans hmax
          · exact (hΨ.ne (hmax'.symm.trans hmax)).elim
        cases h₂ : (2 : ℕ) • (Affine.Point.some (ι a) (ι b) h) with
        | zero => trivial
        | some x' y' h' =>
          apply Or.inl
          change 1 < w x'
          rw [duplication_x h₂, map_div₀, hΦ]
          have hd := duplicationDenominator_ne_zero (h₂ ▸ Affine.Point.some_ne_zero h')
          exact (one_lt_div₀ (zero_lt_iff.mpr ((map_ne_zero w).2 hd))).2 hΨ
      · obtain ⟨e, he⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit t).1 ht
        let ℓ := tangentNumerator V a b * (↑e⁻¹ : A)
        have hιt : ι t ≠ 0 := by rw [← he]; exact (Units.map ι.toMonoidHom e).ne_zero
        have hℓι : ι ℓ = tangentNumerator W (ι a) (ι b) / tangentDenominator W (ι a) (ι b) := by
          rw [← map_tangentNumerator, ← map_tangentDenominator]
          change _ = _ / ι t
          simp only [ℓ, ← he, map_mul, div_eq_mul_inv, map_units_inv]
        have hℓf : f ℓ = tangentNumerator Wbar (f a) (f b) / tangentDenominator Wbar (f a) (f b) := by
          rw [← map_tangentNumerator, ← map_tangentDenominator]
          change _ = _ / f t
          simp only [ℓ, ← he, map_mul, div_eq_mul_inv, map_units_inv]
        have hyv : ι b ≠ W.toAffine.negY (ι a) (ι b) := by
          rw [← sub_ne_zero, ← tangentDenominator_eq_sub_negY, ← map_tangentDenominator]
          exact hιt
        have hyr : f b ≠ Wbar.toAffine.negY (f a) (f b) := by
          rw [← sub_ne_zero, ← tangentDenominator_eq_sub_negY, ← map_tangentDenominator]
          exact ht
        have hιs : W.toAffine.slope (ι a) (ι a) (ι b) (ι b) = ι ℓ := by
          rw [Affine.slope_of_Y_ne rfl hyv, hℓι, tangentDenominator_eq_sub_negY, tangentNumerator]
        have hfs : Wbar.toAffine.slope (f a) (f a) (f b) (f b) = f ℓ := by
          rw [Affine.slope_of_Y_ne rfl hyr, hℓf, tangentDenominator_eq_sub_negY, tangentNumerator]
        rw [two_nsmul, Affine.Point.add_self_of_Y_ne hyv]
        apply Or.inr
        refine ⟨V.toAffine.addX a a ℓ, V.toAffine.addY a a b ℓ, ?_, ?_, ?_⟩
        · change ι (V.toAffine.addX a a ℓ) = _
          rw [hιs]
          exact (Affine.map_addX (W' := V.toAffine) ι a a ℓ).symm
        · change ι (V.toAffine.addY a a b ℓ) = _
          rw [hιs]
          exact (Affine.map_addY (W' := V.toAffine) ι a b a ℓ).symm
        · rw [← Affine.map_addX (W' := V.toAffine), ← Affine.map_addY (W' := V.toAffine), ← hfs]
          exact Affine.nonsingular_add hs hs (fun hxy => hyr hxy.2)

end OMA.S_mo_169116
namespace OMA.S_mo_169116

open scoped Classical
open WeierstrassCurve

private def changeY {K : Type*} [Field K] (C : VariableChange K) (x y : K) : K :=
  (↑C.u⁻¹ : K) ^ 3 * (y - C.s * (x - C.r) - C.t)

private theorem change_tangentDenominator {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : VariableChange K) (x y : K) :
    tangentDenominator (C • W) (changeX C x) (changeY C x y) =
      (↑C.u⁻¹ : K) ^ 3 * tangentDenominator W x y := by
  simp only [tangentDenominator, changeX, changeY, variableChange_a₁, variableChange_a₃]
  ring

private theorem change_tangentNumerator {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : VariableChange K) (x y : K) :
    tangentNumerator (C • W) (changeX C x) (changeY C x y) =
      (↑C.u⁻¹ : K) ^ 4 * (tangentNumerator W x y - C.s * tangentDenominator W x y) := by
  simp only [tangentNumerator, tangentDenominator, changeX, changeY,
    variableChange_a₁, variableChange_a₂, variableChange_a₄]
  ring

private theorem change_affineNonsingular {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : VariableChange K) {x y : K}
    (h : W.toAffine.Nonsingular x y) :
    (C • W).toAffine.Nonsingular (changeX C x) (changeY C x y) := by
  have haux (Z : WeierstrassCurve K) (a b : K) :
      Z.toAffine.Nonsingular a b ↔ Z.toAffine.Equation a b ∧
        (tangentNumerator Z a b ≠ 0 ∨ tangentDenominator Z a b ≠ 0) := by
    rw [Affine.nonsingular_iff', tangentDenominator, tangentNumerator, ← neg_ne_zero]
    ring_nf
  rw [haux, change_tangentNumerator, change_tangentDenominator]
  refine ⟨?_, ?_⟩
  · have he := (W.toAffine.equation_iff x y).1 h.1
    rw [Affine.equation_iff]
    simp only [changeX, changeY, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
    linear_combination (↑C.u⁻¹ : K) ^ 6 * he
  · have hu : (↑C.u⁻¹ : K) ≠ 0 := C.u⁻¹.ne_zero
    by_cases ht : tangentDenominator W x y = 0
    · rw [ht, mul_zero, sub_zero]
      exact Or.inl (mul_ne_zero (pow_ne_zero _ hu) (((haux W x y).1 h).2.resolve_right (not_not_intro ht)))
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ hu) ht)

private def changePoint {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : VariableChange K) :
    W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (changeX C x) (changeY C x y) (change_affineNonsingular W C h)

private theorem change_negY {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : VariableChange K) (x y : K) :
    (C • W).toAffine.negY (changeX C x) (changeY C x y) =
      changeY C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, changeX, changeY, variableChange_a₁, variableChange_a₃]
  ring

private theorem change_addX {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : VariableChange K) (x₁ x₂ ℓ : K) :
    (C • W).toAffine.addX (changeX C x₁) (changeX C x₂) (↑C.u⁻¹ * (ℓ - C.s)) =
      changeX C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, changeX, variableChange_a₁, variableChange_a₂]
  ring

private theorem change_addY {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : VariableChange K) (x₁ x₂ y₁ ℓ : K) :
    (C • W).toAffine.addY (changeX C x₁) (changeX C x₂) (changeY C x₁ y₁)
      (↑C.u⁻¹ * (ℓ - C.s)) =
      changeY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, changeX, changeY,
    variableChange_a₁, variableChange_a₂, variableChange_a₃]
  ring

private theorem change_slope {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : VariableChange K) {x₁ x₂ y₁ y₂ : K}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (changeX C x₁) (changeX C x₂) (changeY C x₁ y₁)
      (changeY C x₂ y₂) = ↑C.u⁻¹ * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hu : (↑C.u⁻¹ : K) ≠ 0 := C.u⁻¹.ne_zero
  by_cases hx : x₁ = x₂
  · subst x₂
    have hy : y₁ ≠ W.toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy' : changeY C x₁ y₁ ≠ (C • W).toAffine.negY (changeX C x₁) (changeY C x₁ y₂) := by
      rw [change_negY]
      intro hh
      apply hy
      unfold changeY at hh
      exact sub_left_injective (sub_left_injective ((mul_right_injective₀ (pow_ne_zero 3 hu)) hh))
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy]
    have hden₁ : y₁ - W.toAffine.negY x₁ y₂ ≠ 0 := sub_ne_zero.mpr hy
    have hden₂ : changeY C x₁ y₁ - (C • W).toAffine.negY (changeX C x₁) (changeY C x₁ y₂) =
        (↑C.u⁻¹ : K) ^ 3 * (y₁ - W.toAffine.negY x₁ y₂) := by
      rw [change_negY]
      unfold changeY
      ring
    have hyEq : y₁ = y₂ := (Affine.Y_eq_of_X_eq h₁ h₂ rfl).resolve_right hy
    subst y₂
    rw [hden₂, ← tangentDenominator_eq_sub_negY]
    change tangentNumerator (C • W) (changeX C x₁) (changeY C x₁ y₁) / _ =
      ↑C.u⁻¹ * (tangentNumerator W x₁ y₁ / tangentDenominator W x₁ y₁ - C.s)
    rw [change_tangentNumerator]
    rw [← tangentDenominator_eq_sub_negY] at hden₁
    field_simp [hu, hden₁] <;> ring
  · have hx' : changeX C x₁ ≠ changeX C x₂ := by
      intro h
      apply hx
      exact sub_left_injective ((mul_right_injective₀ (pow_ne_zero 2 hu)) h)
    have hden : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hden' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    unfold changeX changeY
    have hh : (↑C.u⁻¹ : K) ^ 2 * (x₁ - C.r) - (↑C.u⁻¹ : K) ^ 2 * (x₂ - C.r) =
        (↑C.u⁻¹ : K) ^ 2 * (x₁ - x₂) := by ring
    have hh' : (↑C.u⁻¹ : K) ^ 2 * (x₂ - C.r) - (↑C.u⁻¹ : K) ^ 2 * (x₁ - C.r) =
        (↑C.u⁻¹ : K) ^ 2 * (x₂ - x₁) := by ring
    first | rw [hh] | rw [hh']
    field_simp [hu, hden, hden'] <;> ring

private def changePointHom {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : VariableChange K) :
    W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := changePoint W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁,y₁,h₁⟩) (_ | ⟨x₂,y₂,h₂⟩)
    · rfl
    · rfl
    · rfl
    · have hxiff : changeX C x₁ = changeX C x₂ ↔ x₁ = x₂ := by
        have hu : (↑C.u⁻¹ : K) ≠ 0 := C.u⁻¹.ne_zero
        constructor
        · intro h
          exact sub_left_injective ((mul_right_injective₀ (pow_ne_zero 2 hu)) h)
        · exact congrArg (changeX C)
      have hiff : (changeX C x₁ = changeX C x₂ ∧
          changeY C x₁ y₁ = (C • W).toAffine.negY (changeX C x₂) (changeY C x₂ y₂)) ↔
          x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂ := by
        rw [hxiff, change_negY]
        constructor
        · rintro ⟨rfl, h⟩
          have hu : (↑C.u⁻¹ : K) ≠ 0 := C.u⁻¹.ne_zero
          exact ⟨rfl, sub_left_injective (sub_left_injective ((mul_right_injective₀ (pow_ne_zero 3 hu)) h))⟩
        · rintro ⟨rfl, h⟩
          exact ⟨rfl, congrArg (changeY C x₁) h⟩
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        obtain ⟨hx, hy⟩ := hiff.2 hxy
        exact (Affine.Point.add_of_Y_eq (h₁ := change_affineNonsingular W C h₁)
          (h₂ := change_affineNonsingular W C h₂) hx hy).symm
      · rw [Affine.Point.add_some hxy]
        simp only [changePoint]
        rw [Affine.Point.add_some (fun h => hxy (hiff.1 h))]
        simp only [Affine.Point.some.injEq, change_slope W C h₁.1 h₂.1 hxy, change_addX, change_addY,
          and_self]

end OMA.S_mo_169116
namespace OMA.S_mo_169116

open scoped Classical
open WeierstrassCurve

universe u

private theorem smoothReductionAt_zeroDefect {k : Type u} [Field k] (v : Place k)
    (V : WeierstrassCurve (placeValuation v).valuationSubring)
    (Q : (V.map (algebraMap _ (RatFunc k))).toAffine.Point)
    (hQ : smoothReductionAt (placeValuation v) V Q) :
    pointDuplicationDefect v (V.map (algebraMap _ (RatFunc k))) Q = 0 := by
  let w := placeValuation v
  let W := V.map (algebraMap _ (RatFunc k))
  cases Q with
  | zero => rfl
  | some x y h =>
    have hmax : max (w (duplicationNumerator W x)) (w (duplicationDenominator W x)) =
        (max (w x) 1) ^ 4 := by
      rcases hQ with hp | ⟨a, b, ha, hb, hs⟩
      · obtain ⟨hΦ, hΨ⟩ := valuation_duplication_of_pole w W ⟨⟨V, rfl⟩⟩ x hp
        rw [max_eq_left hp.le, hΦ, max_eq_left hΨ.le]
      · change (a : RatFunc k) = x at ha
        subst x
        rw [smooth_affine_duplication_pair w V a b hs, max_eq_right a.property, one_pow]
    change localDuplicationDefect v W x = 0
    unfold localDuplicationDefect localPoleDegree
    change 4 * ((WithZero.log (max (w x) 1) : ℤ) : ℝ) -
      ((WithZero.log (max (w (duplicationNumerator W x)) (w (duplicationDenominator W x))) : ℤ) : ℝ) = 0
    rw [hmax, WithZero.log_pow, nsmul_eq_mul, Int.cast_mul]
    push_cast
    ring

private def hasSmoothReduction {k : Type u} [Field k] (v : Place k)
    (W : WeierstrassCurve (RatFunc k)) (Q : W.toAffine.Point) : Prop :=
  ∃ (V : WeierstrassCurve (placeValuation v).valuationSubring)
    (hV : W = V.map (algebraMap _ (RatFunc k))),
      smoothReductionAt (placeValuation v) V (hV ▸ Q)

private theorem hasSmoothReduction_duplication {k : Type u} [Field k] (v : Place k)
    {W : WeierstrassCurve (RatFunc k)} {Q : W.toAffine.Point}
    (hQ : hasSmoothReduction v W Q) :
    hasSmoothReduction v W ((2 : ℕ) • Q) := by
  obtain ⟨V, hV, h⟩ := hQ
  subst W
  exact ⟨V, rfl, smoothReductionAt_duplication (placeValuation v) V Q h⟩

private theorem hasSmoothReduction_zeroDefect {k : Type u} [Field k] (v : Place k)
    {W : WeierstrassCurve (RatFunc k)} {Q : W.toAffine.Point}
    (hQ : hasSmoothReduction v W Q) :
    pointDuplicationDefect v W Q = 0 := by
  obtain ⟨V, hV, h⟩ := hQ
  subst W
  exact smoothReductionAt_zeroDefect v V Q h

private theorem changedPointDefect_eq_map {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) (C : VariableChange (RatFunc k))
    (Q : E.toAffine.Point) :
    changedPointDefect v E C Q = pointDuplicationDefect v (C • E) (changePointHom E C Q) := by
  cases Q <;> rfl

private theorem normalizedLocalHeight_of_smoothReduction {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (C : VariableChange (RatFunc k)) (hC : minimalModel v E = C • E)
    (Q : E.toAffine.Point) (hQ : Q ≠ 0)
    (hs : hasSmoothReduction v (C • E) (changePointHom E C Q)) :
    (discOrder v E : ℝ) / 12 ≤ normalizedLocalHeight v E Q := by
  have hall (n : ℕ) : hasSmoothReduction v (C • E) ((2 ^ n : ℕ) • changePointHom E C Q) := by
    induction n with
    | zero => simpa only [pow_zero, one_nsmul]
    | succ n ih =>
      rw [pow_succ, mul_nsmul]
      exact hasSmoothReduction_duplication v ih
  apply normalizedLocalHeight_of_zeroDefect v E C hC Q hQ
  intro n
  rw [changedPointDefect_eq_map, map_nsmul]
  exact hasSmoothReduction_zeroDefect v (hall n)

private def hasSmoothMinimalReduction {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) (Q : E.toAffine.Point) : Prop :=
  ∃ C : VariableChange (RatFunc k), minimalModel v E = C • E ∧
    hasSmoothReduction v (C • E) (changePointHom E C Q)

private theorem normalizedLocalHeight_of_smoothMinimalReduction {k : Type u} [Field k]
    (v : Place k) (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (Q : E.toAffine.Point) (hQ : Q ≠ 0) (hs : hasSmoothMinimalReduction v E Q) :
    (discOrder v E : ℝ) / 12 ≤ normalizedLocalHeight v E Q := by
  obtain ⟨C, hC, h⟩ := hs
  exact normalizedLocalHeight_of_smoothReduction v E C hC Q hQ h

end OMA.S_mo_169116

namespace OMA.S_mo_169116

open WeierstrassCurve

private theorem valuation_y_le_one {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (V : WeierstrassCurve w.valuationSubring) {x y : K}
    (hx : w x ≤ 1) (h : (V.map (algebraMap _ K)).toAffine.Equation x y) :
    w y ≤ 1 := by
  let A := w.valuationSubring
  let W := V.map (algebraMap A K)
  have h₁ : w W.a₁ ≤ 1 := V.a₁.property
  have h₃ : w W.a₃ ≤ 1 := V.a₃.property
  let a : A := ⟨x, hx⟩
  let b : A := a ^ 3 + V.a₂ * a ^ 2 + V.a₄ * a + V.a₆
  have hb : w (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ≤ 1 := b.property
  by_contra! hy
  have hm₁ : w (W.a₁ * x * y) ≤ w y := by
    rw [map_mul, map_mul]
    exact mul_le_of_le_one_left' ((mul_le_mul' h₁ hx).trans_eq (one_mul 1))
  have hm₃ : w (W.a₃ * y) ≤ w y := by
    rw [map_mul]
    exact mul_le_of_le_one_left' h₃
  have he := (W.toAffine.equation_iff x y).1 h
  have he' : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ -
      (W.a₁ * x * y + W.a₃ * y) := by linear_combination he
  have hsum := (w.map_add (W.a₁ * x * y) (W.a₃ * y)).trans (max_le hm₁ hm₃)
  have hy₂ : w y ^ 2 ≤ w y := by
    rw [← map_pow, he']
    exact (w.map_sub _ _).trans (max_le (hb.trans hy.le) hsum)
  exact (not_lt_of_ge hy₂) (by simpa only [pow_one] using pow_lt_pow_right₀ hy (by decide : 1 < 2))

private theorem tangent_nonsingular_iff {K : Type*} [Field K]
    (W : WeierstrassCurve K) (x y : K) :
    W.toAffine.Nonsingular x y ↔ W.toAffine.Equation x y ∧
      (tangentNumerator W x y ≠ 0 ∨ tangentDenominator W x y ≠ 0) := by
  rw [Affine.nonsingular_iff', tangentDenominator, tangentNumerator, ← neg_ne_zero]
  ring_nf

private theorem centered_nonsingular_of_x_ne_zero {K : Type*} [Field K]
    (W : WeierstrassCurve K) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0)
    {x y : K} (hx : x ≠ 0) (he : W.toAffine.Equation x y) :
    W.toAffine.Nonsingular x y := by
  rw [tangent_nonsingular_iff]
  refine ⟨he, ?_⟩
  by_contra! hs
  have hN := hs.1
  have hD := hs.2
  rw [tangentNumerator, h₄, add_zero] at hN
  rw [tangentDenominator, h₃, add_zero] at hD
  have he' := (W.toAffine.equation_iff x y).mp he
  rw [h₃, h₄, h₆] at he'
  change y ^ 2 + W.a₁ * x * y + 0 * y = x ^ 3 + W.a₂ * x ^ 2 + 0 * x + 0 at he'
  have hz : x ^ 3 = 0 := by
    linear_combination x * hN + 2 * he' - y * hD
  exact (pow_ne_zero 3 hx) hz

private theorem smoothReductionAt_centered_of_le_x {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (V : WeierstrassCurve w.valuationSubring)
    (h₃ : (V.map (IsLocalRing.residue _)).a₃ = 0)
    (h₄ : (V.map (IsLocalRing.residue _)).a₄ = 0)
    (h₆ : (V.map (IsLocalRing.residue _)).a₆ = 0)
    {x y : K} (h : (V.map (algebraMap _ K)).toAffine.Nonsingular x y)
    (hx : 1 ≤ w x) : smoothReductionAt w V (.some x y h) := by
  rcases hx.lt_or_eq with hp | hu
  · exact Or.inl hp
  let A := w.valuationSubring
  let a : A := ⟨x, hu.ge⟩
  let b : A := ⟨y, valuation_y_le_one w V hu.ge h.1⟩
  have he : V.toAffine.Equation a b :=
    (Affine.map_equation V.toAffine (f := algebraMap A K) Subtype.val_injective a b).1 h.1
  refine Or.inr ⟨a, b, rfl, rfl, centered_nonsingular_of_x_ne_zero _ h₃ h₄ h₆ ?_ ?_⟩
  · exact (residue_ne_zero_iff_valuation_eq_one w a).2 hu.symm
  · exact he.map (IsLocalRing.residue A)

end OMA.S_mo_169116
namespace OMA.S_mo_169116

open WeierstrassCurve
open scoped Classical

private def tripleU {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x z : R) : R :=
  4*x^3 + W.b₂*x^2*z + 2*W.b₄*x*z^2 + W.b₆*z^3

private def tripleV {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x z : R) : R :=
  x * tripleU W x z - (x^4 - W.b₄*x^2*z^2 - 2*W.b₆*x*z^3 - W.b₈*z^4)

private def tripleF {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x z : R) : R :=
  x * tripleV W x z ^ 2 -
    (6*x^2 + W.b₂*x*z + W.b₄*z^2) * tripleU W x z * tripleV W x z + tripleU W x z ^ 3

private def tripleG {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x z : R) : R :=
  z * tripleV W x z ^ 2

private theorem map_tripleF {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (W : WeierstrassCurve R) (x z : R) :
    f (tripleF W x z) = tripleF (W.map f) (f x) (f z) := by
  simp [tripleF, tripleV, tripleU, map_b₂, map_b₄, map_b₆, map_b₈, map_ofNat]

private theorem map_tripleG {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (W : WeierstrassCurve R) (x z : R) :
    f (tripleG W x z) = tripleG (W.map f) (f x) (f z) := by
  simp [tripleG, tripleV, tripleU, map_b₂, map_b₄, map_b₆, map_b₈, map_ofNat]

private theorem tripleF_centered {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0) (x z : R) :
    tripleF W x z = x ^ 9 := by
  simp [tripleF, tripleV, tripleU, b₄, b₆, b₈, h₃, h₄, h₆]
  ring

private theorem triple_homogeneous {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (x z s : R) :
    tripleF W (s*x) (s*z) = s^9 * tripleF W x z ∧
      tripleG W (s*x) (s*z) = s^9 * tripleG W x z := by
  constructor <;> simp only [tripleF, tripleG, tripleV, tripleU] <;> ring

private theorem tripling_x_aux {K : Type*} [Field K] {W : WeierstrassCurve K}
    {x y u v z t : K}
    {h : W.toAffine.Nonsingular x y} {hu : W.toAffine.Nonsingular u v}
    {hz : W.toAffine.Nonsingular z t}
    (h₂ : (2 : ℕ) • (Affine.Point.some x y h) = .some u v hu)
    (h₃ : (3 : ℕ) • (Affine.Point.some x y h) = .some z t hz) :
    z * tripleG W x 1 = tripleF W x 1 := by
  have hne : x ≠ u := by
    intro hx
    rcases Affine.Y_eq_of_X_eq h.1 hu.1 hx with hy | hy
    · subst u; subst v
      rw [two_nsmul, ← add_zero (Affine.Point.some x y h)] at h₂
      exact (Affine.Point.some_ne_zero h) (add_left_cancel h₂)
    · have he := Affine.Point.add_of_Y_eq (h₁ := h) (h₂ := hu) hx hy
      rw [show (3 : ℕ) = 1 + 2 by decide, add_nsmul, one_nsmul, h₂, he] at h₃
      exact (Affine.Point.some_ne_zero hz) h₃.symm
  rw [show (3 : ℕ) = 1 + 2 by decide, add_nsmul, one_nsmul, h₂,
    Affine.Point.add_some (fun hxy => hne hxy.1)] at h₃
  injection h₃ with hzx
  rw [Affine.slope_of_X_ne hne] at hzx
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy
    rw [two_nsmul, Affine.Point.add_self_of_Y_eq hy] at h₂
    exact (Affine.Point.some_ne_zero hu) h₂.symm
  let d := tangentDenominator W x y
  let n := tangentNumerator W x y
  have hd : d ≠ 0 := by
    dsimp only [d]
    rw [tangentDenominator_eq_sub_negY, sub_ne_zero]
    exact hy
  have hx2 := duplication_x h₂
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy] at h₂
  injection h₂ with hux hvx
  have ht : W.toAffine.slope x x y y = n / d := by
    dsimp only [n,d]
    rw [Affine.slope_of_Y_ne rfl hy, tangentDenominator_eq_sub_negY, tangentNumerator]
  rw [ht] at hux hvx
  have huX : W.toAffine.addX x x (n/d) = u := hux
  change (n/d)^2 + W.a₁*(n/d) - W.a₂ - x - x = u at hux
  simp only [Affine.addY, Affine.negAddY, Affine.negY, huX] at hvx
  have hvx' : -(y + (n/d)*(u-x)) - W.a₁*u - W.a₃ = v := by
    linear_combination hvx
  clear hvx

  change ((y-v)/(x-u))^2 + W.a₁*((y-v)/(x-u)) - W.a₂ - x - u = z at hzx
  have hsec : (y-v)/(x-u) = -(n/d) - W.a₁ - d/(u-x) := by
    rw [← hvx']
    have hden : d = 2*y + W.a₁*x + W.a₃ := rfl
    rw [hden]
    field_simp [hd, sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm] <;> ring
  have hprod : z * (u-x)^2 = x*(u-x)^2 + (2*n+W.a₁*d)*(u-x) + d^2 := by
    rw [hsec] at hzx
    rw [← hzx]
    field_simp [hd, sub_ne_zero.mpr hne.symm] at hux ⊢
    linear_combination hux * (u-x)^2
  have hU : tripleU W x 1 = d^2 := by
    simpa [tripleU, duplicationDenominator, d] using duplicationDenominator_eq h.1
  have hV : tripleV W x 1 = -(u-x)*d^2 := by
    rw [duplicationDenominator_eq h.1] at hx2
    have he : u * d^2 = duplicationNumerator W x :=
      (eq_div_iff (pow_ne_zero 2 hd)).mp hx2
    change x * tripleU W x 1 - (x^4 - W.b₄*x^2*1^2 - 2*W.b₆*x*1^3 - W.b₈*1^4) = _
    simp only [one_pow, mul_one, hU]
    change x * d^2 - duplicationNumerator W x = _
    rw [← he]
    ring
  have hL : 6*x^2+W.b₂*x+W.b₄ = 2*n+W.a₁*d := by
    unfold n d tangentNumerator tangentDenominator b₂ b₄
    ring
  simp only [tripleF, tripleG, one_mul, mul_one, one_pow, hU, hV, hL]
  linear_combination hprod * d^4

private theorem centered_tripling_preserves_x {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (V : WeierstrassCurve w.valuationSubring)
    (h₃ : (V.map (IsLocalRing.residue _)).a₃ = 0)
    (h₄ : (V.map (IsLocalRing.residue _)).a₄ = 0)
    (h₆ : (V.map (IsLocalRing.residue _)).a₆ = 0)
    {x y : K} (h : (V.map (algebraMap _ K)).toAffine.Nonsingular x y)
    (hx : 1 ≤ w x) :
    smoothReductionAt w V ((3 : ℕ) • (Affine.Point.some x y h)) := by
  let A := w.valuationSubring
  let ι : A →+* K := algebraMap _ _
  let f : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue _
  let W := V.map ι
  cases h₂ : (2 : ℕ) • (Affine.Point.some x y h) with
  | zero =>
    have he : (3 : ℕ) • (Affine.Point.some x y h) = .some x y h := by
      rw [show (3 : ℕ) = 1 + 2 by decide, add_nsmul, one_nsmul, h₂]
      rfl
    rw [he]
    exact smoothReductionAt_centered_of_le_x w V h₃ h₄ h₆ h hx
  | some u v hu =>
    cases h₃P : (3 : ℕ) • (Affine.Point.some x y h) with
    | zero => trivial
    | some z t hz =>
      apply smoothReductionAt_centered_of_le_x w V h₃ h₄ h₆ hz
      have he := tripling_x_aux h₂ h₃P
      have haux (a b : A) (he' : z * ι (tripleG V a b) = ι (tripleF V a b))
          (hv : f (tripleF V a b) ≠ 0) : 1 ≤ w z := by
        have hg : w (ι (tripleG V a b)) ≤ 1 := (tripleG V a b).property
        have hf : w (ι (tripleF V a b)) = 1 :=
          (residue_ne_zero_iff_valuation_eq_one w _).1 hv
        rw [← he', map_mul] at hf
        calc
          1 = w z * w (ι (tripleG V a b)) := hf.symm
          _ ≤ w z := mul_le_of_le_one_right' hg
      by_cases hp : 1 < w x
      · have hx₀ : x ≠ 0 := by
          intro hz'; simp [hz'] at hp
        have hb : w x⁻¹ < 1 := by simpa only [map_inv₀] using inv_lt_one_of_one_lt₀ hp
        let b : A := ⟨x⁻¹, hb.le⟩
        have hfb : f b = 0 :=
          (IsLocalRing.residue_eq_zero_iff b).2 ((w.mem_maximalIdeal_iff).2 hb)
        apply haux 1 b
        · rw [map_tripleG, map_tripleF, map_one]
          change z * tripleG W 1 x⁻¹ = tripleF W 1 x⁻¹
          obtain ⟨hhf, hhg⟩ := triple_homogeneous W x 1 x⁻¹
          rw [inv_mul_cancel₀ hx₀, mul_one] at hhf hhg
          rw [hhf, hhg, mul_left_comm, he]
        · rw [map_tripleF, map_one, hfb, tripleF_centered _ h₃ h₄ h₆, one_pow]
          exact one_ne_zero
      · let a : A := ⟨x, le_of_not_gt hp⟩
        apply haux a 1
        · rw [map_tripleF, map_tripleG, map_one]
          exact he
        · rw [map_tripleF, tripleF_centered _ h₃ h₄ h₆]
          exact pow_ne_zero _ ((residue_ne_zero_iff_valuation_eq_one w a).2 (le_antisymm a.property hx))

end OMA.S_mo_169116
namespace OMA.S_mo_169116

open WeierstrassCurve
open scoped Classical

private def hasUnitOrPoleX {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) {W : WeierstrassCurve K} : W.toAffine.Point → Prop
  | .zero => True
  | .some x _ _ => 1 ≤ w x

private theorem centered_smooth_iff {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (V : WeierstrassCurve w.valuationSubring)
    (h₃ : (V.map (IsLocalRing.residue _)).a₃ = 0)
    (h₄ : (V.map (IsLocalRing.residue _)).a₄ = 0)
    (h₆ : (V.map (IsLocalRing.residue _)).a₆ = 0)
    (Q : (V.map (algebraMap _ K)).toAffine.Point) :
    smoothReductionAt w V Q ↔ hasUnitOrPoleX w Q := by
  cases Q with
  | zero => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | some x y h =>
    refine ⟨?_, smoothReductionAt_centered_of_le_x w V h₃ h₄ h₆ h⟩
    rintro (hp | ⟨a, b, ha, _, hs⟩)
    · exact hp.le
    change 1 ≤ w x
    rw [← ha]
    have hne : IsLocalRing.residue _ a ≠ 0 := by
      intro hz
      let W := V.map (IsLocalRing.residue w.valuationSubring)
      let z := IsLocalRing.residue w.valuationSubring b
      have he := (W.toAffine.equation_iff 0 z).1 (hz ▸ hs.1)
      have he' : z^2 = 0 := by
        have h₃' : W.a₃ = 0 := h₃
        have h₆' : W.a₆ = 0 := h₆
        change z^2 + W.a₁*0*z + W.a₃*z = 0^3 + W.a₂*0^2 + W.a₄*0 + W.a₆ at he
        simpa only [h₃', h₆', zero_mul, mul_zero, add_zero, zero_pow (by decide : 3 ≠ 0),
          zero_pow (by decide : 2 ≠ 0)] using he
      have hz' : IsLocalRing.residue _ b = 0 := by
        by_contra hn
        exact pow_ne_zero 2 hn he'
      rw [hz, hz', tangent_nonsingular_iff] at hs
      simpa only [tangentNumerator, tangentDenominator, h₃, h₄, zero_pow (by decide : 2 ≠ 0),
        mul_zero, zero_add, sub_zero, ne_self_iff_false, or_self] using hs.2
    exact ((residue_ne_zero_iff_valuation_eq_one w a).1 hne).ge

private theorem centered_mul_of_goodX {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (W : WeierstrassCurve K) (hI : W.IsIntegral w.valuationSubring)
    (h₃ : w W.a₃ < 1) (h₄ : w W.a₄ < 1) (h₆ : w W.a₆ < 1)
    (Q : W.toAffine.Point) (hq : hasUnitOrPoleX w Q) :
    hasUnitOrPoleX w ((2 : ℕ) • Q) ∧ hasUnitOrPoleX w ((3 : ℕ) • Q) := by
  obtain ⟨V, rfl⟩ := hI.integral
  let f := IsLocalRing.residue w.valuationSubring
  have hr (a : w.valuationSubring) (ha : w (a : K) < 1) : f a = 0 :=
    (IsLocalRing.residue_eq_zero_iff a).2 ((w.mem_maximalIdeal_iff).2 ha)
  have hr₃ : (V.map f).a₃ = 0 := hr V.a₃ h₃
  have hr₄ : (V.map f).a₄ = 0 := hr V.a₄ h₄
  have hr₆ : (V.map f).a₆ = 0 := hr V.a₆ h₆
  have hs := centered_smooth_iff w V hr₃ hr₄ hr₆
  refine ⟨(hs _).mp (smoothReductionAt_duplication w V Q ((hs _).mpr hq)), (hs _).mp ?_⟩
  cases Q with
  | zero =>
    change smoothReductionAt w V ((3 : ℕ) • (0 : (V.map (algebraMap _ K)).toAffine.Point))
    rw [nsmul_zero]
    trivial
  | some x y h => exact centered_tripling_preserves_x w V hr₃ hr₄ hr₆ h hq

private theorem addX_unitOrPole {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (W : WeierstrassCurve K) {x y s : K}
    (ha₁ : w W.a₁ < 1) (ha₂ : w W.a₂ < 1)
    (hx : w x < 1) (hy : w y < 1) (hs : 1 ≤ w s) :
    1 ≤ w (W.toAffine.addX x y s) := by
  have hs₂ : 1 ≤ w s ^ 2 := one_le_pow₀ hs
  have ha : w (W.a₁ * s) < w s ^ 2 := by
    rw [map_mul, pow_two]
    exact mul_lt_mul_of_pos_right (ha₁.trans_le hs) (zero_lt_one.trans_le hs)
  change 1 ≤ w (s ^ 2 + W.a₁ * s - W.a₂ - x - y)
  have hfirst : w (s ^ 2 + W.a₁ * s) = w s ^ 2 := by
    rw [w.map_add_eq_of_lt_left, map_pow]
    simpa only [map_pow] using ha
  have hsub {a b : K} (ha : w a = w s ^ 2) (hb : w b < 1) : w (a-b) = w s^2 := by
    rw [w.map_sub_eq_of_lt_left, ha]
    exact hb.trans_le (ha.symm ▸ hs₂)
  rw [hsub (hsub (hsub hfirst ha₂) hx) hy]
  exact hs₂

private theorem addX_pole_of_slope {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (W : WeierstrassCurve K) {x y s : K}
    (ha₁ : w W.a₁ ≤ 1) (ha₂ : w W.a₂ ≤ 1)
    (hx : w x ≤ 1) (hy : w y ≤ 1) (hs : 1 < w s) :
    1 < w (W.toAffine.addX x y s) := by
  have hs₂ : 1 < w s ^ 2 := one_lt_pow₀ hs (by decide)
  have ha : w (W.a₁ * s) < w s ^ 2 := by
    rw [map_mul, pow_two]
    exact mul_lt_mul_of_pos_right (ha₁.trans_lt hs) (zero_lt_one.trans hs)
  have hfirst : w (s ^ 2 + W.a₁ * s) = w s ^ 2 := by
    rw [w.map_add_eq_of_lt_left, map_pow]
    simpa only [map_pow] using ha
  have hsub {a b : K} (ha : w a = w s ^ 2) (hb : w b ≤ 1) : w (a-b) = w s^2 := by
    rw [w.map_sub_eq_of_lt_left, ha]
    exact hb.trans_lt (ha.symm ▸ hs₂)
  change 1 < w (s ^ 2 + W.a₁ * s - W.a₂ - x - y)
  rw [hsub (hsub (hsub hfirst ha₂) hx) hy]
  exact hs₂

private theorem origin_tangent {K : Type*} [Field K] (W : WeierstrassCurve K)
    (h : W.toAffine.Nonsingular 0 0) (ha₃ : W.a₃ ≠ 0) :
    W.toAffine.slope 0 0 0 0 = W.a₄ / W.a₃ := by
  have hn : (0 : K) ≠ W.toAffine.negY 0 0 := by
    simpa [Affine.negY] using (Ne.symm (neg_ne_zero.mpr ha₃))
  rw [Affine.slope_of_Y_ne rfl hn]
  simp [Affine.negY]

private theorem origin_double {K : Type*} [Field K] (W : WeierstrassCurve K)
    (h : W.toAffine.Nonsingular 0 0) (ha₃ : W.a₃ ≠ 0) :
    ∃ ht : W.toAffine.Nonsingular
        (W.toAffine.addX 0 0 (W.a₄ / W.a₃)) (W.toAffine.addY 0 0 0 (W.a₄ / W.a₃)),
      (2 : ℕ) • (Affine.Point.some 0 0 h) = .some _ _ ht := by
  have hn : (0 : K) ≠ W.toAffine.negY 0 0 := by
    simpa [Affine.negY] using (Ne.symm (neg_ne_zero.mpr ha₃))
  have hs := origin_tangent W h ha₃
  have ht := Affine.nonsingular_add h h (fun hxy => hn hxy.2)
  refine ⟨hs ▸ ht, ?_⟩
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hn]
  simp only [Affine.Point.some.injEq, hs, and_self]

private theorem origin_double_flat {K : Type*} [Field K] (W : WeierstrassCurve K)
    (h : W.toAffine.Nonsingular 0 0) (ha₃ : W.a₃ ≠ 0) (ha₄ : W.a₄ = 0) :
    ∃ ht : W.toAffine.Nonsingular (-W.a₂) (W.a₁ * W.a₂ - W.a₃),
      (2 : ℕ) • (Affine.Point.some 0 0 h) = .some _ _ ht := by
  obtain ⟨ht, hh⟩ := origin_double W h ha₃
  have hx : W.toAffine.addX 0 0 (W.a₄ / W.a₃) = -W.a₂ := by simp [Affine.addX, ha₄]
  have hy : W.toAffine.addY 0 0 0 (W.a₄ / W.a₃) = W.a₁ * W.a₂ - W.a₃ := by
    simp [Affine.addY, Affine.negAddY, Affine.negY, hx, ha₄]
  exact ⟨hx ▸ hy ▸ ht, by simpa only [hx, hy] using hh⟩

private theorem flat_origin_three_good {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (W : WeierstrassCurve K) (h : W.toAffine.Nonsingular 0 0)
    (ha₁ : w W.a₁ < 1) (ha₂ : w W.a₂ < 1) (ha₃ : W.a₃ ≠ 0) (ha₄ : W.a₄ = 0)
    (hval : w W.a₂ ≤ w W.a₃) :
    hasUnitOrPoleX w ((3 : ℕ) • (Affine.Point.some 0 0 h)) := by
  obtain ⟨ht, hh⟩ := origin_double_flat W h ha₃ ha₄
  rw [show (3 : ℕ) = 1 + 2 by decide, add_nsmul, one_nsmul, hh]
  by_cases hz : W.a₂ = 0
  · rw [Affine.Point.add_of_Y_eq (by simp [hz]) (by simp [Affine.negY, hz])]
    trivial
  · have hne : (0 : K) ≠ -W.a₂ := by simpa using hz
    rw [Affine.Point.add_some (fun hn => hne hn.1)]
    apply addX_unitOrPole w W ha₁ ha₂ (by simp) (by simpa only [w.map_neg] using ha₂)
    rw [Affine.slope_of_X_ne hne]
    have he : (0 - (W.a₁ * W.a₂ - W.a₃)) / (0 - -W.a₂) = W.a₃ / W.a₂ - W.a₁ := by
      field_simp [hz] <;> ring
    rw [he, w.map_sub_eq_of_lt_left]
    · rw [map_div₀]
      exact (one_le_div₀ (zero_lt_iff.mpr ((map_ne_zero w).2 hz))).2 hval
    · rw [map_div₀]
      exact ha₁.trans_le ((one_le_div₀ (zero_lt_iff.mpr ((map_ne_zero w).2 hz))).2 hval)

private theorem flat_origin_four_good {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (W : WeierstrassCurve K) (h : W.toAffine.Nonsingular 0 0)
    (ha₁ : w W.a₁ < 1) (ha₂ : w W.a₂ < 1)
    (ha₃ : W.a₃ ≠ 0) (ha₄ : W.a₄ = 0)
    (hval : w (W.a₃ - W.a₁ * W.a₂) ≤ w W.a₂ ^ 2) :
    hasUnitOrPoleX w ((4 : ℕ) • (Affine.Point.some 0 0 h)) := by
  obtain ⟨ht, hh⟩ := origin_double_flat W h ha₃ ha₄
  let Q : W.toAffine.Point := .some (-W.a₂) (W.a₁*W.a₂-W.a₃) ht
  have hneg : -Q = .some (-W.a₂) 0 (by
      have hn := (Affine.nonsingular_neg ..).2 ht
      simpa [Affine.negY] using hn) := by
    rw [show -Q = .some _ _ ((Affine.nonsingular_neg ..).2 ht) from rfl]
    simp only [Affine.Point.some.injEq, true_and, Affine.negY]
    ring
  have hQ : hasUnitOrPoleX w ((2 : ℕ) • (-Q)) := by
    rw [hneg, two_nsmul]
    by_cases hs : W.a₃ - W.a₁ * W.a₂ = 0
    · rw [Affine.Point.add_self_of_Y_eq (by
        change 0 = -0 - W.a₁ * (-W.a₂) - W.a₃
        linear_combination hs)]
      trivial
    · have hne : (0 : K) ≠ W.toAffine.negY (-W.a₂) 0 := by
        have he : W.toAffine.negY (-W.a₂) 0 = -(W.a₃-W.a₁*W.a₂) := by
          simp only [Affine.negY, neg_zero, zero_sub]; ring
        rw [he]
        exact Ne.symm (neg_ne_zero.mpr hs)
      rw [Affine.Point.add_self_of_Y_ne hne]
      apply addX_unitOrPole w W ha₁ ha₂ (by simpa only [w.map_neg] using ha₂) (by simpa only [w.map_neg] using ha₂)
      rw [Affine.slope_of_Y_ne rfl hne]
      have he : (3 * (-W.a₂)^2 + 2*W.a₂*(-W.a₂) + W.a₄ - W.a₁*0) /
          (0-W.toAffine.negY (-W.a₂) 0) = W.a₂ ^ 2 / (W.a₃-W.a₁*W.a₂) := by
        congr 1 <;> simp [ha₄, Affine.negY] <;> ring
      rw [he, map_div₀, map_pow]
      exact (one_le_div₀ (zero_lt_iff.mpr ((map_ne_zero w).2 hs))).2 hval
  have hnegX (P : W.toAffine.Point) : hasUnitOrPoleX w (-P) ↔ hasUnitOrPoleX w P := by
    cases P <;> rfl
  rw [show (4 : ℕ) = 2*2 by decide, mul_nsmul, hh]
  rw [smul_neg] at hQ
  exact (hnegX _).1 hQ

end OMA.S_mo_169116
namespace OMA.S_mo_169116

open WeierstrassCurve
open scoped Classical
universe u

private def unitChange {K : Type*} [Field K] (r s t : K) : VariableChange K :=
  ⟨1,r,s,t⟩

private theorem integral_unitChange {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) {W : WeierstrassCurve K} (hI : W.IsIntegral w.valuationSubring)
    {r s t : K} (hr : w r ≤ 1) (hs : w s ≤ 1) (ht : w t ≤ 1) :
    (unitChange r s t • W).IsIntegral w.valuationSubring := by
  obtain ⟨V, rfl⟩ := hI.integral
  let A := w.valuationSubring
  let D : VariableChange A := ⟨1, ⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩
  refine ⟨⟨D • V, ?_⟩⟩
  ext <;> rfl

private theorem unitChange_disc {K : Type*} [Field K] (W : WeierstrassCurve K) (r s t : K) :
    (unitChange r s t • W).Δ = W.Δ := by simp [unitChange, variableChange_Δ]

private theorem unitChange_c4 {K : Type*} [Field K] (W : WeierstrassCurve K) (r s t : K) :
    (unitChange r s t • W).c₄ = W.c₄ := by simp [unitChange, variableChange_c₄]

private theorem centered_change {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (V : WeierstrassCurve w.valuationSubring)
    {x y : K} (h : (V.map (algebraMap _ K)).toAffine.Nonsingular x y)
    (hs : ¬ smoothReductionAt w V (.some x y h)) :
    let W := V.map (algebraMap _ K)
    let Z := unitChange x 0 y • W
    Z.IsIntegral w.valuationSubring ∧ w Z.a₃ < 1 ∧ w Z.a₄ < 1 ∧ Z.a₆ = 0 := by
  let A := w.valuationSubring
  let ι : A →+* K := algebraMap _ _
  let f : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue _
  let W := V.map ι
  have hx : w x ≤ 1 := le_of_not_gt (fun h => hs (Or.inl h))
  have hy := valuation_y_le_one w V hx h.1
  let a : A := ⟨x,hx⟩
  let b : A := ⟨y,hy⟩
  have he : V.toAffine.Equation a b :=
    (Affine.map_equation V.toAffine (f := ι) Subtype.val_injective a b).1 h.1
  have hred : ¬ (V.map f).toAffine.Nonsingular (f a) (f b) := fun h' =>
    hs (Or.inr ⟨a,b,rfl,rfl,h'⟩)
  rw [tangent_nonsingular_iff] at hred
  have hND : tangentNumerator (V.map f) (f a) (f b) = 0 ∧
      tangentDenominator (V.map f) (f a) (f b) = 0 := by
    push Not at hred
    exact hred (he.map f)
  rw [← map_tangentNumerator, ← map_tangentDenominator] at hND
  have hN := (w.mem_maximalIdeal_iff).1 ((IsLocalRing.residue_eq_zero_iff _).1 hND.1)
  have hD := (w.mem_maximalIdeal_iff).1 ((IsLocalRing.residue_eq_zero_iff _).1 hND.2)
  change w (ι (tangentNumerator V a b)) < 1 at hN
  change w (ι (tangentDenominator V a b)) < 1 at hD
  rw [map_tangentNumerator] at hN
  rw [map_tangentDenominator] at hD
  refine ⟨integral_unitChange w ⟨⟨V,rfl⟩⟩ hx (by simp) hy, ?_, ?_, ?_⟩
  · have hdEq : (unitChange x 0 y • W).a₃ = tangentDenominator W x y := by
      simp only [unitChange, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul,
        tangentDenominator]
      ring
    rw [hdEq]
    exact hD
  · have hval : (unitChange x 0 y • W).a₄ = tangentNumerator W x y := by
      simp only [unitChange, variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul,
        zero_mul, mul_zero, sub_zero, add_zero, tangentNumerator]
      ring
    rw [hval]
    exact hN
  · have he' := (W.toAffine.equation_iff x y).1 h.1
    simp only [unitChange, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
    change y^2 + W.a₁*x*y + W.a₃*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ at he'
    linear_combination -he'

private theorem valuation_a1_lt_of_flat {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (W : WeierstrassCurve K) (hI : W.IsIntegral w.valuationSubring)
    (h₂ : w W.a₂ < 1) (h₃ : w W.a₃ < 1) (h₄ : W.a₄ = 0) (hc : w W.c₄ < 1) :
    w W.a₁ < 1 := by
  obtain ⟨V, rfl⟩ := hI.integral
  let A := w.valuationSubring
  let f : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue _
  have hr (a : A) : f a = 0 ↔ w (a : K) < 1 :=
    (IsLocalRing.residue_eq_zero_iff a).trans w.mem_maximalIdeal_iff
  have h₂' : f V.a₂ = 0 := (hr _).2 h₂
  have h₃' : f V.a₃ = 0 := (hr _).2 h₃
  let ι : A →+* K := algebraMap A K
  change (V.map ι).a₄ = 0 at h₄
  change w (V.map ι).c₄ < 1 at hc
  have h₄' : f V.a₄ = 0 := (hr _).2 (show w (V.map ι).a₄ < 1 by
    rw [h₄, map_zero]; exact zero_lt_one)
  have hc' : f V.c₄ = 0 := (hr _).2 (show w (ι V.c₄) < 1 by rw [← map_c₄]; exact hc)
  rw [← map_c₄] at hc'
  simp [c₄, b₂, b₄, h₂', h₃', h₄'] at hc'
  exact (hr V.a₁).1 hc'

private theorem exists_place_uniformizer {k : Type u} [Field k] (v : Place k) :
    ∃ π : RatFunc k, placeValuation v π = WithZero.exp (-1) := by
  cases v with
  | none => exact ⟨1 / RatFunc.X, RatFunc.inftyValuation.X_inv k⟩
  | some p => exact p.valuation_exists_uniformizer (RatFunc k)

private theorem valuation_le_exp_pred {a : WithZero (Multiplicative ℤ)} {n : ℤ}
    (ha : a < WithZero.exp n) : a ≤ WithZero.exp (n-1) := by
  by_cases h : a = 0
  · simp [h]
  have hh : WithZero.log a < n := (WithZero.log_lt_iff_lt_exp h).2 ha
  exact (WithZero.log_le_iff_le_exp h).1 (by omega)

private theorem minimal_model_scale_contradiction {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] (C : VariableChange (RatFunc k))
    (hΔ : (C • E).Δ = (minimalModel v E).Δ)
    {π : RatFunc k} (hπ : placeValuation v π = WithZero.exp (-1))
    (h₁ : placeValuation v (C • E).a₁ < 1)
    (h₂ : placeValuation v (C • E).a₂ ≤ WithZero.exp (-2))
    (h₃ : placeValuation v (C • E).a₃ ≤ WithZero.exp (-3))
    (h₄ : (C • E).a₄ = 0) (h₆ : (C • E).a₆ = 0) : False := by
  let w := placeValuation v
  have hπ₀ : π ≠ 0 := by
    intro h; rw [h, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  let D := scaleChange (Units.mk0 π hπ₀)
  have hscale (n : ℕ) (a : RatFunc k) :
      w (((D.u⁻¹ : (RatFunc k)ˣ) : RatFunc k)^n * a) = WithZero.exp (n : ℤ) * w a := by
    rw [map_mul, map_pow]
    have he : w (((D.u⁻¹ : (RatFunc k)ˣ) : RatFunc k)) = WithZero.exp 1 := by
      change w π⁻¹ = _
      rw [map_inv₀, hπ, ← WithZero.exp_neg]
      rfl
    rw [he, ← WithZero.exp_nsmul]
    simp
  have hbound (n : ℕ) (a : RatFunc k) (ha : w a ≤ WithZero.exp (-(n : ℤ))) :
      w (((D.u⁻¹ : (RatFunc k)ˣ) : RatFunc k)^n * a) ≤ 1 := by
    rw [hscale]
    calc
      _ ≤ WithZero.exp (n : ℤ) * WithZero.exp (-(n : ℤ)) := mul_le_mul_of_nonneg_left ha zero_le
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have h₁' : w (C • E).a₁ ≤ WithZero.exp (-1) := by
    simpa using (valuation_le_exp_pred (n := 0) (by simpa using h₁))
  have hI : integralAt v ((D*C) • E) := by
    rw [mul_smul]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [variableChange_a₁, D, scaleChange] using hbound 1 _ h₁'
    · simpa [variableChange_a₂, D, scaleChange] using hbound 2 _ h₂
    · simpa [variableChange_a₃, D, scaleChange] using hbound 3 _ h₃
    · simp [variableChange_a₄, D, scaleChange, h₄]
    · simp [variableChange_a₆, D, scaleChange, h₆]
  have hm := (minimalModel_spec v E).2.2 (D*C) hI
  change w ((D*C) • E).Δ ≤ w (minimalModel v E).Δ at hm
  rw [mul_smul, variableChange_Δ, hscale, hΔ] at hm
  have hp := zero_lt_iff.mpr (minimalModel_discriminant_ne_zero v E)
  have he : 1 < WithZero.exp (12 : ℤ) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact (not_lt_of_ge hm) (lt_mul_of_one_lt_left hp he)

end OMA.S_mo_169116
namespace OMA.S_mo_169116

open WeierstrassCurve
open scoped Classical
universe u

private theorem map_changePoint_mul {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A B : VariableChange K) (P : W.toAffine.Point) :
    ((mul_smul A B W) ▸ changePointHom W (A * B) P) =
      changePointHom (B • W) A (changePointHom W B P) := by
  cases P with
  | zero =>
    have hz (Y Y' : WeierstrassCurve K) (e : Y = Y') :
        (e ▸ (0 : Y.toAffine.Point)) = (0 : Y'.toAffine.Point) := by subst Y'; rfl
    exact hz _ _ (mul_smul A B W)
  | some x y h =>
    have hX : changeX (A * B) x = changeX A (changeX B x) := by
      simp only [changeX, VariableChange.mul_def, mul_inv_rev, Units.val_mul]
      have he : (↑B.u⁻¹ : K) * ↑B.u = 1 := Units.inv_mul B.u
      linear_combination -(↑A.u⁻¹ : K)^2 * A.r * ((↑B.u⁻¹ : K) * ↑B.u + 1) * he
    have hY : changeY (A * B) x y = changeY A (changeX B x) (changeY B x y) := by
      simp only [changeY, changeX, VariableChange.mul_def, mul_inv_rev, Units.val_mul]
      have he : (↑B.u⁻¹ : K) * ↑B.u = 1 := Units.inv_mul B.u
      have h3 : (↑B.u⁻¹ : K)^3 * ↑B.u^3 = 1 := by rw [← mul_pow, he, one_pow]
      linear_combination (↑A.u⁻¹ : K)^3 * (A.r*A.s-A.t) * h3 +
        (↑A.u⁻¹ : K)^3 * A.s * (B.r-x) * (↑B.u⁻¹ : K)^2 * he
    have hp (W₁ W₂ : WeierstrassCurve K) (he : W₁ = W₂)
        {a b c d : K} (ha : W₁.toAffine.Nonsingular a b) (hb : W₂.toAffine.Nonsingular c d)
        (hac : a = c) (hbd : b = d) :
        (he ▸ Affine.Point.some a b ha) = Affine.Point.some c d hb := by
      subst W₂; subst c; subst d; rfl
    exact hp _ _ (mul_smul A B W)
      (change_affineNonsingular W (A * B) h)
      (change_affineNonsingular (B • W) A (change_affineNonsingular W B h)) hX hY

private theorem normalizedLocalHeight_of_equalDisc_smooth {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (C : VariableChange (RatFunc k)) (hC : (C • E).Δ = (minimalModel v E).Δ)
    (Q : E.toAffine.Point) (hQ : Q ≠ 0)
    (hs : hasSmoothReduction v (C • E) (changePointHom E C Q)) :
    (discOrder v E : ℝ) / 12 ≤ normalizedLocalHeight v E Q := by
  have hall (n : ℕ) : hasSmoothReduction v (C • E) ((2 ^ n : ℕ) • changePointHom E C Q) := by
    induction n with
    | zero => simpa only [pow_zero, one_nsmul]
    | succ n ih =>
      rw [pow_succ, mul_nsmul]
      exact hasSmoothReduction_duplication v ih
  have he (n : ℕ) : changedPointDefect v E C ((2 ^ n : ℕ) • Q) = 0 := by
    rw [changedPointDefect_eq_map, map_nsmul]
    exact hasSmoothReduction_zeroDefect v (hall n)
  have hd : (discOrder v E : ℝ) =
      -((WithZero.log (placeValuation v (C • E).Δ) : ℤ) : ℝ) := by
    exact_mod_cast (hC.symm ▸ discOrder_cast v E)
  rw [← changedLocalHeight_eq v E C, hd]
  cases Q with
  | zero => exact (hQ rfl).elim
  | some x y h =>
    unfold changedLocalHeight changedPointPole
    simp_rw [he, zero_div, tsum_zero, sub_zero]
    linarith [localPoleDegree_nonneg v (changeX C x)]

private theorem centered_12_good_of_small_multiple {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (W : WeierstrassCurve K) (hI : W.IsIntegral w.valuationSubring)
    (h₃ : w W.a₃ < 1) (h₄ : w W.a₄ < 1) (h₆ : w W.a₆ < 1)
    (Q : W.toAffine.Point) :
    (hasUnitOrPoleX w ((2 : ℕ) • Q) ∨ hasUnitOrPoleX w ((3 : ℕ) • Q) ∨
      hasUnitOrPoleX w ((4 : ℕ) • Q)) → hasUnitOrPoleX w ((12 : ℕ) • Q) := by
  let hm := centered_mul_of_goodX w W hI h₃ h₄ h₆
  rintro (h | h | h)
  · simpa only [← mul_nsmul] using (hm _ (hm _ h).1).2
  · simpa only [← mul_nsmul] using (hm _ (hm _ h).1).1
  · simpa only [← mul_nsmul] using (hm _ h).2

private theorem hasSmoothReduction_of_goodX {k : Type u} [Field k] (v : Place k)
    (W : WeierstrassCurve (RatFunc k)) (hI : integralAt v W)
    (h₃ : placeValuation v W.a₃ < 1) (h₄ : placeValuation v W.a₄ < 1)
    (h₆ : placeValuation v W.a₆ < 1)
    (Q : W.toAffine.Point) (hQ : hasUnitOrPoleX (placeValuation v) Q) :
    hasSmoothReduction v W Q := by
  let w := placeValuation v
  obtain ⟨V, hV⟩ := ((integralAt_iff v W).1 hI).integral
  subst W
  let f := IsLocalRing.residue w.valuationSubring
  have hr (a : w.valuationSubring) (ha : w (a : RatFunc k) < 1) : f a = 0 :=
    (IsLocalRing.residue_eq_zero_iff a).2 ((w.mem_maximalIdeal_iff).2 ha)
  exact ⟨V, rfl, (centered_smooth_iff w V (hr V.a₃ h₃) (hr V.a₄ h₄) (hr V.a₆ h₆) Q).2 hQ⟩

private theorem flat_origin_small_multiple {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (C : VariableChange (RatFunc k)) (hΔ : (C • E).Δ = (minimalModel v E).Δ)
    (hI : integralAt v (C • E)) (hc : placeValuation v (C • E).c₄ < 1)
    (h₃ : placeValuation v (C • E).a₃ < 1) (h₃' : (C • E).a₃ ≠ 0)
    (h₄ : (C • E).a₄ = 0) (h₆ : (C • E).a₆ = 0)
    (h : (C • E).toAffine.Nonsingular 0 0) :
    let P := Affine.Point.some 0 0 h
    hasUnitOrPoleX (placeValuation v) ((2 : ℕ) • P) ∨
      hasUnitOrPoleX (placeValuation v) ((3 : ℕ) • P) ∨
      hasUnitOrPoleX (placeValuation v) ((4 : ℕ) • P) := by
  let w := placeValuation v
  let W := C • E
  by_cases h₂ : 1 ≤ w W.a₂
  · obtain ⟨ht, hh⟩ := origin_double_flat W h h₃' h₄
    left
    rw [hh]
    change 1 ≤ w (-W.a₂)
    rw [w.map_neg]
    exact h₂
  have h₂' := lt_of_not_ge h₂
  have h₁ := valuation_a1_lt_of_flat w W ((integralAt_iff v W).1 hI) h₂' h₃ h₄ hc
  by_cases hcompat : w W.a₂ ≤ w W.a₃
  · exact Or.inr (Or.inl (flat_origin_three_good w W h h₁ h₂' h₃' h₄ hcompat))
  right; right
  obtain ⟨π,hπ⟩ := exists_place_uniformizer v
  have h₂le : w W.a₂ ≤ WithZero.exp (-1) := by
    simpa using valuation_le_exp_pred (n := 0) (by simpa using h₂')
  have h₂eq : w W.a₂ = WithZero.exp (-1) := by
    by_contra hne
    have hh₂ := valuation_le_exp_pred (lt_of_le_of_ne h₂le hne)
    have hh₃ := valuation_le_exp_pred ((lt_of_not_ge hcompat).trans_le hh₂)
    exact minimal_model_scale_contradiction v E C hΔ hπ h₁ hh₂ hh₃ h₄ h₆
  have h₃le := valuation_le_exp_pred ((lt_of_not_ge hcompat).trans_eq h₂eq)
  have h₂sq : w W.a₂ ^ 2 = WithZero.exp (-2) := by
    rw [h₂eq, ← WithZero.exp_nsmul]
    norm_num
  have h₁le : w W.a₁ ≤ WithZero.exp (-1) := by
    simpa using valuation_le_exp_pred (n := 0) (by simpa using h₁)
  apply flat_origin_four_good w W h h₁ h₂' h₃' h₄
  apply (w.map_sub _ _).trans
  rw [max_le_iff, h₂sq, map_mul, h₂eq]
  refine ⟨h₃le, ?_⟩
  calc
    _ ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-1 : ℤ) :=
      mul_le_mul_of_nonneg_right h₁le zero_le
    _ = _ := by rw [← WithZero.exp_add]; rfl

end OMA.S_mo_169116
namespace OMA.S_mo_169116

open WeierstrassCurve
open scoped Classical
universe u

private theorem smoothToCentered_goodX {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (V : WeierstrassCurve w.valuationSubring)
    {x y : K} {h : (V.map (algebraMap _ K)).toAffine.Nonsingular x y}
    (hb : ¬ smoothReductionAt w V (.some x y h))
    (P : (V.map (algebraMap _ K)).toAffine.Point) (hp : smoothReductionAt w V P) :
    hasUnitOrPoleX w (changePointHom _ (unitChange x 0 y) P) := by
  let W := V.map (algebraMap _ K)
  let A := w.valuationSubring
  let f : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue _
  let Wbar := V.map f
  have hx : w x ≤ 1 := le_of_not_gt (fun hh => hb (Or.inl hh))
  have hy := valuation_y_le_one w V hx h.1
  let a : A := ⟨x,hx⟩
  let b : A := ⟨y,hy⟩
  have he : V.toAffine.Equation a b :=
    (Affine.map_equation V.toAffine (f := algebraMap A K) Subtype.val_injective a b).1 h.1
  have hbad : ¬ Wbar.toAffine.Nonsingular (f a) (f b) := fun hh =>
    hb (Or.inr ⟨a,b,rfl,rfl,hh⟩)
  have hden : tangentDenominator Wbar (f a) (f b) = 0 := by
    by_contra hn
    exact hbad ((tangent_nonsingular_iff Wbar _ _).2 ⟨he.map f, Or.inr hn⟩)
  cases P with
  | zero => trivial
  | some q r hq =>
    change 1 ≤ w (changeX (unitChange x 0 y) q)
    simp only [changeX, unitChange, inv_one, Units.val_one, one_pow, one_mul]
    rcases hp with hp | ⟨c,d,hc,hd,hs⟩
    · rw [w.map_sub_eq_of_lt_left (hx.trans_lt hp)]
      exact hp.le
    · by_contra! hs'
      have hr : f c = f a := by
        apply sub_eq_zero.mp
        rw [← map_sub]
        exact (IsLocalRing.residue_eq_zero_iff _).2
          ((w.mem_maximalIdeal_iff).2 (show w ((c : K) - x) < 1 by rw [hc]; exact hs'))
      have hy' : f d = f b := by
        rcases Affine.Y_eq_of_X_eq hs.1 (he.map f) hr with hh | hh
        · exact hh
        · rw [tangentDenominator_eq_sub_negY, sub_eq_zero] at hden
          exact hh.trans hden.symm
      exact hbad (hr ▸ hy' ▸ hs)

private theorem smoothReductionAt_tripling {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (V : WeierstrassCurve w.valuationSubring)
    (P : (V.map (algebraMap _ K)).toAffine.Point) (hp : smoothReductionAt w V P) :
    smoothReductionAt w V ((3 : ℕ) • P) := by
  by_contra hb
  cases h₃ : (3 : ℕ) • P with
  | zero => rw [h₃] at hb; exact hb trivial
  | some x y h =>
    let C := unitChange x 0 y
    let W := V.map (algebraMap _ K)
    let Z := C • W
    have hred : ¬ smoothReductionAt w V (.some x y h) := h₃ ▸ hb
    obtain ⟨hI, h₃', h₄, h₆⟩ := centered_change w V h hred
    have h₆' : w Z.a₆ < 1 := by change w Z.a₆ < 1; rw [show Z.a₆ = 0 from h₆, map_zero]; exact zero_lt_one
    have hpx := smoothToCentered_goodX w V hred P hp
    have htrip := (centered_mul_of_goodX w Z hI h₃' h₄ h₆' _ hpx).2
    rw [← map_nsmul, h₃] at htrip
    change 1 ≤ w (changeX C x) at htrip
    simp [C, changeX, unitChange] at htrip

private theorem smoothReductionAt_twelve {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (V : WeierstrassCurve w.valuationSubring)
    (P : (V.map (algebraMap _ K)).toAffine.Point) (hp : smoothReductionAt w V P) :
    smoothReductionAt w V ((12 : ℕ) • P) := by
  simpa only [← mul_nsmul] using
    smoothReductionAt_duplication w V _ (smoothReductionAt_duplication w V _
      (smoothReductionAt_tripling w V P hp))

set_option maxHeartbeats 800000 in
private theorem normalizedLocalHeight_additive {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (hc : placeValuation v (minimalModel v E).c₄ < 1)
    (P : E.toAffine.Point) (hP : (12 : ℕ) • P ≠ 0) :
    (discOrder v E : ℝ) / 12 ≤ normalizedLocalHeight v E ((12 : ℕ) • P) := by
  let K := RatFunc k
  let w := placeValuation v
  obtain ⟨B,hB⟩ := (minimalModel_spec v E).1
  have hI : integralAt v (B • E) := hB ▸ (minimalModel_spec v E).2.1
  obtain ⟨V,hV⟩ := ((integralAt_iff v _).1 hI).integral
  let W := V.map (algebraMap _ K)
  change B • E = W at hV
  let tr (Y Y' : WeierstrassCurve K) (e : Y = Y') (Q : Y.toAffine.Point) :
      Y'.toAffine.Point := e ▸ Q
  let R : W.toAffine.Point := tr _ _ hV (changePointHom E B P)
  have hm (n : ℕ) : tr _ _ hV (changePointHom E B (n • P)) = n • R := by
    rw [map_nsmul]
    have hn (Y Y' : WeierstrassCurve K) (e : Y = Y') (Q : Y.toAffine.Point) :
        tr Y Y' e (n • Q) = n • tr Y Y' e Q := by subst Y'; rfl
    exact hn _ _ _ _
  have htPt (Y Y' : WeierstrassCurve K) (e : Y = Y') (Q : Y.toAffine.Point)
      {x y : K} (h : Y'.toAffine.Nonsingular x y)
      (he : tr Y Y' e Q = .some x y h) :
      ∃ h' : Y.toAffine.Nonsingular x y, Q = .some x y h' := by
    subst Y'
    exact ⟨h, he⟩
  by_cases hs : smoothReductionAt w V R
  · apply normalizedLocalHeight_of_equalDisc_smooth v E B (congrArg WeierstrassCurve.Δ hB.symm) _ hP
    refine ⟨V,hV,?_⟩
    change smoothReductionAt w V (tr _ _ hV (changePointHom E B (12 • P)))
    rw [hm]
    exact smoothReductionAt_twelve w V R hs
  cases hR : R with
  | zero => rw [hR] at hs; exact (hs trivial).elim
  | some x y h =>
    let D := unitChange x 0 y
    let C := D * B
    let Z := C • E
    have hZ : Z = D • W := (mul_smul D B E).trans (congrArg (D • ·) hV)
    obtain ⟨hJ, h₃, h₄, h₆⟩ := centered_change w V h (hR ▸ hs)
    have hI' : integralAt v Z := (integralAt_iff v _).2 (hZ.symm ▸ hJ)
    have hΔ : Z.Δ = (minimalModel v E).Δ := by rw [hZ, unitChange_disc, ← hV, ← hB]
    have hc' : w Z.c₄ < 1 := by rw [hZ, unitChange_c4, ← hV, ← hB]; exact hc
    have h₃' : w Z.a₃ < 1 := hZ.symm ▸ h₃
    have h₄' : w Z.a₄ < 1 := hZ.symm ▸ h₄
    have h₆' : Z.a₆ = 0 := hZ.symm ▸ h₆
    have hCZ : tr Z (D • W) hZ (changePointHom E C P) =
        changePointHom W D (.some x y h) := by
      have hcancel (Y Y' : WeierstrassCurve K) (e : Y = Y') (Q : Y.toAffine.Point) :
          tr (D • Y) (D • Y') (congrArg (D • ·) e) (changePointHom Y D Q) =
            changePointHom Y' D (tr Y Y' e Q) := by subst Y'; rfl
      have htrans (Y Y' Y'' : WeierstrassCurve K) (e : Y = Y') (e' : Y' = Y'')
          (Q : Y.toAffine.Point) :
          tr Y Y'' (e.trans e') Q = tr Y' Y'' e' (tr Y Y' e Q) := by
        subst Y'; subst Y''; rfl
      change tr _ _ ((mul_smul D B E).trans (congrArg (D • ·) hV)) _ = _
      rw [htrans _ _ _ (mul_smul D B E) (congrArg (D • ·) hV)]
      have hh : tr Z (D • (B • E)) (mul_smul D B E) (changePointHom E C P) =
          changePointHom (B • E) D (changePointHom E B P) := map_changePoint_mul E D B P
      rw [hh, hcancel _ _ hV]
      exact congrArg (changePointHom W D) hR
    have hO : ∃ h0 : Z.toAffine.Nonsingular 0 0, changePointHom E C P = .some 0 0 h0 := by
      have h0 : (D • W).toAffine.Nonsingular 0 0 := by
        simpa only [D, unitChange, changeX, changeY, sub_self, mul_zero, zero_sub, sub_zero] using
          change_affineNonsingular W D h
      have hPt : changePointHom W D (.some x y h) = .some 0 0 h0 := by
        change Affine.Point.some (changeX D x) (changeY D x y) _ = _
        simp [D, unitChange, changeX, changeY]
      rw [hPt] at hCZ
      exact htPt _ _ hZ _ h0 hCZ
    obtain ⟨h0,h0P⟩ := hO
    let O : Z.toAffine.Point := .some 0 0 h0
    have h₆v : w Z.a₆ < 1 := by rw [h₆', map_zero]; exact zero_lt_one
    have hsmooth (hgood : hasUnitOrPoleX w ((12 : ℕ) • O)) :
        (discOrder v E : ℝ) / 12 ≤ normalizedLocalHeight v E ((12 : ℕ) • P) := by
      apply normalizedLocalHeight_of_equalDisc_smooth v E C hΔ _ hP
      rw [map_nsmul, h0P]
      exact hasSmoothReduction_of_goodX v Z hI' h₃' h₄' h₆v _ hgood
    by_cases ha₃ : Z.a₃ = 0
    · apply hsmooth
      apply centered_12_good_of_small_multiple w Z ((integralAt_iff v Z).1 hI') h₃' h₄' h₆v
      left
      rw [two_nsmul, Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, ha₃])]
      trivial
    let s := Z.a₄ / Z.a₃
    by_cases hpole : 1 < w s
    · apply hsmooth
      apply centered_12_good_of_small_multiple w Z ((integralAt_iff v Z).1 hI') h₃' h₄' h₆v
      left
      obtain ⟨ht, hq⟩ := origin_double Z h0 ha₃
      change hasUnitOrPoleX w ((2 : ℕ) • (Affine.Point.some 0 0 h0))
      rw [hq]
      exact (addX_pole_of_slope w Z hI'.1 hI'.2.1 (by simp) (by simp) hpole).le
    let F := unitChange (0 : K) s 0
    let T := F * C
    let U := T • E
    have hU : U = F • Z := mul_smul F C E
    have hIU : integralAt v U := (integralAt_iff v _).2 <| hU.symm ▸
      integral_unitChange w ((integralAt_iff v Z).1 hI') (by simp) (le_of_not_gt hpole) (by simp)
    have hUΔ : U.Δ = (minimalModel v E).Δ := by rw [hU, unitChange_disc, hΔ]
    have hUc : w U.c₄ < 1 := by rw [hU, unitChange_c4]; exact hc'
    have hU₃ : U.a₃ = Z.a₃ := by simp [hU, F, unitChange, variableChange_a₃]
    have hU₄ : U.a₄ = 0 := by
      rw [hU]
      simpa [F, unitChange, variableChange_a₄, s] using sub_eq_zero.mpr (div_mul_cancel₀ Z.a₄ ha₃).symm
    have hU₆ : U.a₆ = 0 := by simp [hU, F, unitChange, variableChange_a₆, h₆']
    have hU₃v : w U.a₃ < 1 := hU₃.symm ▸ h₃'
    have hU0 : ∃ hh : U.toAffine.Nonsingular 0 0, changePointHom E T P = .some 0 0 hh := by
      have hnew : (F • Z).toAffine.Nonsingular 0 0 := by
        simpa [F, changeX, changeY, unitChange] using change_affineNonsingular Z F h0
      have hxy : changePointHom Z F (Affine.Point.some 0 0 h0) = .some 0 0 hnew := by
        change Affine.Point.some (changeX F 0) (changeY F 0 0) _ = _
        simp [F, changeX, changeY, unitChange]
      have hmap := map_changePoint_mul E F C P
      rw [h0P, hxy] at hmap
      exact htPt _ _ hU _ hnew hmap
    obtain ⟨hu0, huP⟩ := hU0
    have hf := flat_origin_small_multiple v E T hUΔ hIU hUc hU₃v (hU₃.symm ▸ ha₃) hU₄ hU₆ hu0
    have hv₄ : w U.a₄ < 1 := by rw [hU₄, map_zero]; exact zero_lt_one
    have hv₆ : w U.a₆ < 1 := by rw [hU₆, map_zero]; exact zero_lt_one
    apply normalizedLocalHeight_of_equalDisc_smooth v E T hUΔ _ hP
    rw [map_nsmul, huP]
    exact hasSmoothReduction_of_goodX v U hIU hU₃v hv₄ hv₆ _
      (centered_12_good_of_small_multiple w U ((integralAt_iff v U).1 hIU) hU₃v hv₄ hv₆ _ hf)

end OMA.S_mo_169116

namespace OMA.S_mo_169116

open Polynomial
universe u

private theorem rationalDerivative_fraction {k : Type u} [Field k] (x : RatFunc k)
    (p q : Polynomial k) (hq : q ≠ 0)
    (he : x = algebraMap (Polynomial k) (RatFunc k) p / algebraMap (Polynomial k) (RatFunc k) q) :
    rationalDerivative x =
      algebraMap (Polynomial k) (RatFunc k) (p.derivative * q - p * q.derivative) /
        algebraMap (Polynomial k) (RatFunc k) q ^ 2 := by
  have h := (RatFunc.num_mul_eq_mul_denom_iff hq).2 he
  have hd := congrArg Polynomial.derivative h
  simp only [Polynomial.derivative_mul] at hd
  have heq :
      (x.num.derivative * x.denom - x.num * x.denom.derivative) * q ^ 2 =
        (p.derivative * q - p * q.derivative) * x.denom ^ 2 := by
    linear_combination x.denom * q * hd -
      (x.denom.derivative * q + x.denom * q.derivative) * h
  unfold rationalDerivative
  dsimp only
  rw [div_eq_div_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero x.denom_ne_zero))
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hq)), ← map_pow, ← map_pow, ← map_mul, ← map_mul, heq]

private theorem rationalDerivative_add {k : Type u} [Field k] (x y : RatFunc k) :
    rationalDerivative (x + y) = rationalDerivative x + rationalDerivative y := by
  let i := algebraMap (Polynomial k) (RatFunc k)
  have hx : i x.denom ≠ 0 := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have hy : i y.denom ≠ 0 := RatFunc.algebraMap_ne_zero y.denom_ne_zero
  have he : x + y = i (x.num * y.denom + y.num * x.denom) / i (x.denom * y.denom) := by
    rw [map_add, map_mul, map_mul, map_mul, mul_comm (i y.num), ← div_add_div _ _ hx hy]
    rw [RatFunc.num_div_denom, RatFunc.num_div_denom]
  rw [rationalDerivative_fraction _ _ _ (mul_ne_zero x.denom_ne_zero y.denom_ne_zero) he]
  unfold rationalDerivative
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, map_add, map_sub, map_mul]
  change _ / (i x.denom * i y.denom) ^ 2 = _ / (i x.denom) ^ 2 + _ / (i y.denom) ^ 2
  field_simp
  ring

private theorem rationalDerivative_mul {k : Type u} [Field k] (x y : RatFunc k) :
    rationalDerivative (x * y) = rationalDerivative x * y + x * rationalDerivative y := by
  let i := algebraMap (Polynomial k) (RatFunc k)
  have hx : i x.denom ≠ 0 := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have hy : i y.denom ≠ 0 := RatFunc.algebraMap_ne_zero y.denom_ne_zero
  have he : x * y = i (x.num * y.num) / i (x.denom * y.denom) := by
    rw [map_mul, map_mul, ← div_mul_div_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]
  rw [rationalDerivative_fraction _ _ _ (mul_ne_zero x.denom_ne_zero y.denom_ne_zero) he]
  unfold rationalDerivative
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  conv_rhs =>
    congr
    · congr; rfl; rw [← RatFunc.num_div_denom y]
    · congr; rw [← RatFunc.num_div_denom x]; rfl
  change _ / (i x.denom * i y.denom) ^ 2 = _ / (i x.denom) ^ 2 * (i y.num / i y.denom) +
    (i x.num / i x.denom) * (_ / (i y.denom) ^ 2)
  field_simp
  ring

private theorem rationalDerivative_zero {k : Type u} [Field k] :
    rationalDerivative (0 : RatFunc k) = 0 := by
  simp [rationalDerivative]

private theorem rationalDerivative_one {k : Type u} [Field k] :
    rationalDerivative (1 : RatFunc k) = 0 := by
  simp [rationalDerivative]

private theorem rationalDerivative_neg {k : Type u} [Field k] (x : RatFunc k) :
    rationalDerivative (-x) = -rationalDerivative x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← rationalDerivative_add, neg_add_cancel, rationalDerivative_zero]

private theorem rationalDerivative_sub {k : Type u} [Field k] (x y : RatFunc k) :
    rationalDerivative (x - y) = rationalDerivative x - rationalDerivative y := by
  simp only [sub_eq_add_neg, rationalDerivative_add, rationalDerivative_neg]

private theorem rationalDerivative_pow {k : Type u} [Field k] (x : RatFunc k) (n : ℕ) :
    rationalDerivative (x ^ n) = n * x ^ (n - 1) * rationalDerivative x := by
  induction n with
  | zero => simp [rationalDerivative_one]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ x (n+1), rationalDerivative_mul, ih]
      simp only [Nat.add_one_sub_one, Nat.cast_succ]
      rw [pow_succ x n]
      ring

private theorem rationalDerivative_inv {k : Type u} [Field k] {x : RatFunc k} (hx : x ≠ 0) :
    rationalDerivative x⁻¹ = -rationalDerivative x / x ^ 2 := by
  have h := rationalDerivative_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, rationalDerivative_one] at h
  field_simp [hx] at h ⊢
  linear_combination -h

end OMA.S_mo_169116
namespace OMA.S_mo_169116

open IsDedekindDomain Polynomial
universe u

private theorem polynomialDerivative_mem_pow {k : Type u} [Field k]
    (v : HeightOneSpectrum (Polynomial k)) (a : Polynomial k) (n : ℕ)
    (ha : a ∈ v.asIdeal ^ (n+1)) : a.derivative ∈ v.asIdeal ^ n := by
  let g := Submodule.IsPrincipal.generator v.asIdeal
  have hg : v.asIdeal = Ideal.span {g} := (Ideal.span_singleton_generator _).symm
  rw [hg, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha ⊢
  obtain ⟨b,rfl⟩ := ha
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
  simp only [Nat.add_one_sub_one, pow_succ]
  exact dvd_add ⟨Polynomial.C ((n+1 : ℕ) : k) * g.derivative * b, by ring⟩ ⟨g * b.derivative, by ring⟩

private theorem intValuation_derivative_le {k : Type u} [Field k]
    (v : HeightOneSpectrum (Polynomial k)) (a : Polynomial k) :
    v.intValuation a.derivative ≤ WithZero.exp 1 * v.intValuation a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [v.intValuation_eq_exp_neg_multiplicity ha, ← WithZero.exp_add]
  generalize ha' : multiplicity v.asIdeal (Ideal.span ({a} : Set (Polynomial k))) = n
  cases n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, add_zero]
    exact (v.intValuation_le_one _).trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; decide)
  | succ n =>
    have hh : a ∈ v.asIdeal ^ (n+1) := (v.intValuation_le_pow_iff_mem _ _).1 (by
      rw [v.intValuation_eq_exp_neg_multiplicity ha, ha'])
    rw [show (1 + -(↑(n+1) : ℤ)) = -(n : ℤ) by omega]
    exact (v.intValuation_le_pow_iff_mem _ _).2 (polynomialDerivative_mem_pow v a n hh)

private theorem finite_rationalDerivative_le {k : Type u} [Field k]
    (v : HeightOneSpectrum (Polynomial k)) (x : RatFunc k) :
    v.valuation (RatFunc k) (rationalDerivative x) ≤
      WithZero.exp 1 * v.valuation (RatFunc k) x := by
  let w := v.valuation (RatFunc k)
  let i := algebraMap (Polynomial k) (RatFunc k)
  let a := x.num
  let b := x.denom
  have h₀ : v.intValuation b ≠ 0 := v.intValuation_ne_zero _ x.denom_ne_zero
  have hx : x = i a / i b := (RatFunc.num_div_denom x).symm
  have hh : w x = v.intValuation a / v.intValuation b := by
    rw [hx, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap]
  unfold rationalDerivative
  change w (i (a.derivative*b-a*b.derivative) / i b^2) ≤ WithZero.exp 1 * w x
  rw [map_div₀, map_pow, v.valuation_of_algebraMap, v.valuation_of_algebraMap, hh]
  apply (div_le_iff₀ (pow_pos (zero_lt_iff.mpr h₀) _)).2
  have hEq : WithZero.exp (1 : ℤ) * (v.intValuation a / v.intValuation b) *
      v.intValuation b ^ 2 = WithZero.exp 1 * v.intValuation a * v.intValuation b := by
    rw [pow_two, ← mul_assoc, mul_assoc (WithZero.exp (1 : ℤ)), div_mul_cancel₀ _ h₀]
  rw [hEq]
  apply ((v.intValuation).map_sub _ _).trans
  rw [max_le_iff, map_mul, map_mul]
  refine ⟨mul_le_mul_of_nonneg_right (intValuation_derivative_le v a) zero_le, ?_⟩
  calc
    _ ≤ v.intValuation a * (WithZero.exp 1 * v.intValuation b) :=
      mul_le_mul_of_nonneg_left (intValuation_derivative_le v b) zero_le
    _ = _ := by ac_rfl

private theorem finite_rationalDerivative_integral {k : Type u} [Field k]
    (v : HeightOneSpectrum (Polynomial k)) (x : RatFunc k)
    (hx : v.valuation (RatFunc k) x ≤ 1) :
    v.valuation (RatFunc k) (rationalDerivative x) ≤ 1 := by
  have hh : v.intValuation x.denom = 1 := by
    apply v.intValuation_eq_one_iff.2
    exact (v.valuation_div_le_one_iff (K := RatFunc k) x.num x.denom_ne_zero
      (v.isPrime.notMem_of_isCoprime_of_mem x.isCoprime_num_denom.symm)).1
      ((RatFunc.num_div_denom x).symm ▸ hx)
  unfold rationalDerivative
  rw [map_div₀, map_pow, v.valuation_of_algebraMap, v.valuation_of_algebraMap, hh, one_pow, div_one]
  exact v.intValuation_le_one _

private theorem natDegree_derivative_sub_prod_le {k : Type u} [Field k] (a b : Polynomial k)
    (h : a.derivative*b-a*b.derivative ≠ 0) :
    ((a.derivative*b-a*b.derivative).natDegree : ℤ) ≤ a.natDegree + b.natDegree - 1 := by
  have hm : 0 < a.natDegree ∨ 0 < b.natDegree := by
    by_contra! hn
    have ha := Polynomial.eq_C_of_natDegree_le_zero hn.1
    have hb := Polynomial.eq_C_of_natDegree_le_zero hn.2
    exact h (by rw [ha,hb]; simp)
  have hab : 1 ≤ (a.natDegree : ℤ) + b.natDegree := by omega
  have hh₁ : ((a.derivative*b).natDegree : ℤ) ≤ a.natDegree + b.natDegree - 1 := by
    by_cases ha : a.natDegree = 0
    · have he : a.derivative = 0 := by
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_le_zero ha.le]
        exact Polynomial.derivative_C
      rw [he, zero_mul, Polynomial.natDegree_zero, Nat.cast_zero, sub_nonneg]
      exact hab
    · have h₁ := Polynomial.natDegree_mul_le (p := a.derivative) (q := b)
      have h₂ := Polynomial.natDegree_derivative_le a
      omega
  have hh₂ : ((a*b.derivative).natDegree : ℤ) ≤ a.natDegree + b.natDegree - 1 := by
    by_cases hb : b.natDegree = 0
    · have he : b.derivative = 0 := by
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_le_zero hb.le]
        exact Polynomial.derivative_C
      rw [he, mul_zero, Polynomial.natDegree_zero, Nat.cast_zero, sub_nonneg]
      exact hab
    · have h₁ := Polynomial.natDegree_mul_le (p := a) (q := b.derivative)
      have h₂ := Polynomial.natDegree_derivative_le b
      omega
  have hle := Polynomial.natDegree_sub_le (a.derivative*b) (a*b.derivative)
  exact (Int.ofNat_le.2 hle).trans (by rw [Nat.cast_max]; exact max_le hh₁ hh₂)

set_option maxHeartbeats 650000 in
private theorem infty_rationalDerivative_le {k : Type u} [Field k] (x : RatFunc k) :
    placeValuation none (rationalDerivative x) ≤ WithZero.exp (-1) * placeValuation none x := by
  classical
  by_cases h : rationalDerivative x = 0
  · rw [h, map_zero]; exact zero_le
  have hx : x ≠ 0 := by
    intro hh
    rw [hh, rationalDerivative_zero] at h
    exact h rfl
  have hdeg : (rationalDerivative x).intDegree ≤ x.intDegree - 1 := by
    let i := algebraMap (Polynomial k) (RatFunc k)
    let a := x.num
    let b := x.denom
    let p := a.derivative*b-a*b.derivative
    have hp : p ≠ 0 := by
      intro hp
      apply h
      change i p / i b ^ 2 = 0
      rw [hp, map_zero, zero_div]
    have hi := RatFunc.algebraMap_ne_zero x.denom_ne_zero
    have hh : (p.natDegree : ℤ) ≤ (a.natDegree : ℤ) + b.natDegree - 1 :=
      natDegree_derivative_sub_prod_le a b hp
    change (i p / i b ^ 2).intDegree ≤ (a.natDegree : ℤ) - b.natDegree - 1
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp) (pow_ne_zero _ hi),
      pow_two, RatFunc.intDegree_mul hi hi, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    change (p.natDegree : ℤ) - ((b.natDegree : ℤ) + b.natDegree) ≤ _
    omega
  change RatFunc.inftyValuation k _ ≤ WithZero.exp (-1) * RatFunc.inftyValuation k _
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_nonzero k h, RatFunc.inftyValuation_of_nonzero k hx,
    ← WithZero.exp_add, WithZero.exp_le_exp]
  omega

private theorem rationalDerivative_valuation_le {k : Type u} [Field k] (v : Place k) (x : RatFunc k) :
    placeValuation v (rationalDerivative x) ≤ WithZero.exp 1 * placeValuation v x := by
  cases v with
  | some v => exact finite_rationalDerivative_le v x
  | none =>
    exact (infty_rationalDerivative_le x).trans (mul_le_mul_of_nonneg_right
      ((WithZero.exp_le_exp).2 (by decide)) zero_le)

private theorem rationalDerivative_integral {k : Type u} [Field k] (v : Place k) (x : RatFunc k)
    (h : placeValuation v x ≤ 1) : placeValuation v (rationalDerivative x) ≤ 1 := by
  cases v with
  | some v => exact finite_rationalDerivative_integral v x h
  | none =>
    refine (infty_rationalDerivative_le x).trans ((mul_le_mul_of_nonneg_left h zero_le).trans ?_)
    rw [mul_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
    decide

end OMA.S_mo_169116
namespace OMA.S_mo_169116

open WeierstrassCurve
universe u

private theorem rationalDerivative_natCast {k : Type u} [Field k] (n : ℕ) :
    rationalDerivative (n : RatFunc k) = 0 := by
  induction n with
  | zero => exact rationalDerivative_zero
  | succ n ih => rw [Nat.cast_succ, rationalDerivative_add, ih, rationalDerivative_one, zero_add]

private theorem rationalDerivative_c4_cube {k : Type u} [Field k]
    (W : WeierstrassCurve (RatFunc k)) (h : (2 : k) = 0 ∨ (3 : k) = 0) :
    rationalDerivative (W.c₄ ^ 3) = 0 := by
  rcases h with h | h
  · letI : CharP k 2 := (CharP.charP_iff_prime_eq_zero (by decide)).2 h
    letI : CharP (RatFunc k) 2 := inferInstance
    rw [W.c₄_of_char_two, ← pow_mul, rationalDerivative_pow]
    rw [show ((12 : ℕ) : RatFunc k) = 0 from (CharP.cast_eq_zero_iff (RatFunc k) 2 12).2 (by decide), zero_mul, zero_mul]
  · letI : CharP k 3 := (CharP.charP_iff_prime_eq_zero (by decide)).2 h
    letI : CharP (RatFunc k) 3 := inferInstance
    rw [rationalDerivative_pow]
    rw [show ((3 : ℕ) : RatFunc k) = 0 from CharP.cast_eq_zero (RatFunc k) 3, zero_mul, zero_mul]

private theorem differential_disc_nonzero {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] (h : (2 : k) = 0 ∨ (3 : k) = 0)
    (hj : rationalDerivative E.j ≠ 0) : rationalDerivative E.Δ ≠ 0 := by
  intro hd
  apply hj
  unfold j
  rw [Units.val_inv_eq_inv_val, E.coe_Δ', rationalDerivative_mul,
    rationalDerivative_c4_cube E h, rationalDerivative_inv E.isUnit_Δ.ne_zero, hd]
  simp

private theorem rationalDerivative_disc_ratio {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) (C : VariableChange (RatFunc k))
    (h : (2 : k) = 0 ∨ (3 : k) = 0) :
    rationalDerivative ((C • E).Δ) / (C • E).Δ = rationalDerivative E.Δ / E.Δ := by
  have h12 : (12 : RatFunc k) = 0 := by
    rcases h with h | h
    · have hh := congrArg (RatFunc.C : k →+* RatFunc k) h
      simp only [map_ofNat, map_zero] at hh
      rw [show (12 : RatFunc k) = 6*2 by norm_num, hh, mul_zero]
    · have hh := congrArg (RatFunc.C : k →+* RatFunc k) h
      simp only [map_ofNat, map_zero] at hh
      rw [show (12 : RatFunc k) = 4*3 by norm_num, hh, mul_zero]
  rw [variableChange_Δ, rationalDerivative_mul, rationalDerivative_pow]
  simp only [show ((12 : ℕ) : RatFunc k) = 0 from h12, zero_mul, zero_add]
  exact mul_div_mul_left _ _ (pow_ne_zero _ C.u⁻¹.ne_zero)

private theorem integral_disc_derivative_factor {k : Type u} [Field k] (v : Place k)
    (W : WeierstrassCurve (RatFunc k)) (hI : integralAt v W)
    (h : (2 : k) = 0 ∨ (3 : k) = 0) :
    ∃ b : RatFunc k, placeValuation v b ≤ 1 ∧ rationalDerivative W.Δ ^ 2 = W.c₄ * b ^ 2 := by
  let w := placeValuation v
  let A := w.valuationSubring
  let ι : A →+* RatFunc k := algebraMap _ _
  obtain ⟨V, hV⟩ := ((integralAt_iff v W).1 hI).integral
  change W = V.map ι at hV
  let D (a : A) : A := ⟨rationalDerivative (ι a), rationalDerivative_integral v _ a.property⟩
  have hD (a : A) : ι (D a) = rationalDerivative (ι a) := rfl
  rcases h with h | h
  · letI : CharP k 2 := (CharP.charP_iff_prime_eq_zero (by decide)).2 h
    letI : CharP (RatFunc k) 2 := inferInstance
    let b : A := V.a₁^2 * D V.b₈ + 3 * V.a₃^3 * D V.a₁ +
      3 * V.a₁ * V.a₃^2 * D V.a₃
    refine ⟨ι b, b.property, ?_⟩
    have hh : rationalDerivative W.Δ = W.a₁^2 * ι b := by
      rw [Δ_of_char_two]
      simp only [rationalDerivative_add, rationalDerivative_mul, rationalDerivative_pow]
      rw [hV]
      simp only [b, map_add, map_pow, map_mul, map_ofNat, hD, map_a₁, map_a₃, map_b₈]
      simp only [show ((4 : ℕ) : RatFunc k) = 0 from (CharP.cast_eq_zero_iff (RatFunc k) 2 4).2 (by decide),
        zero_mul, zero_add, add_zero]
      norm_num
      ring
    rw [hh, c₄_of_char_two]
    ring
  · letI : CharP k 3 := (CharP.charP_iff_prime_eq_zero (by decide)).2 h
    letI : CharP (RatFunc k) 3 := inferInstance
    let b : A := -(2 * D V.b₂ * V.b₈ + V.b₂ * D V.b₈)
    refine ⟨ι b,b.property,?_⟩
    have hh : rationalDerivative W.Δ = W.b₂ * ι b := by
      have h8 : rationalDerivative (8 : RatFunc k) = 0 := rationalDerivative_natCast 8
      rw [Δ_of_char_three]
      simp only [rationalDerivative_sub, rationalDerivative_neg, rationalDerivative_mul,
        rationalDerivative_pow, h8, zero_mul, zero_add]
      rw [hV]
      simp only [b, map_neg, map_add, map_mul, map_ofNat, hD, map_b₂, map_b₈]
      simp only [show ((3 : ℕ) : RatFunc k) = 0 from CharP.cast_eq_zero (RatFunc k) 3,
        mul_zero, zero_mul, zero_add, sub_zero]
      norm_num
      ring
    rw [hh, c₄_of_char_three]
    ring

end OMA.S_mo_169116
open scoped BigOperators ComplexConjugate Classical

namespace OMA.S_mo_169116

open Finset

universe u

private def multiplicativePlace {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) : Prop :=
  0 < discOrder v E ∧ placeValuation v (minimalModel v E).c₄ = 1

private noncomputable def localConductor {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] : ℝ := by
  classical
  exact tameConductorExponent v E +
    if (2 : k) = 0 ∨ (3 : k) = 0 then wildConductorExponent v E else 0

private theorem localConductor_nonneg {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    0 ≤ localConductor v E := by
  classical
  have ht : 0 ≤ tameConductorExponent v E := by
    dsimp only [tameConductorExponent]
    split_ifs <;> norm_num
  have hw : 0 ≤ wildConductorExponent v E := by
    unfold wildConductorExponent
    apply tsum_nonneg
    intro i
    apply mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    split_ifs <;> norm_num
  unfold localConductor
  split_ifs
  · exact add_nonneg ht hw
  · simpa only [add_zero] using ht

private theorem integral_c4_le_one {k : Type u} [Field k] {v : Place k}
    {W : WeierstrassCurve (RatFunc k)} (hI : integralAt v W) :
    placeValuation v W.c₄ ≤ 1 := by
  obtain ⟨V, hV⟩ := ((integralAt_iff v W).1 hI).integral
  subst W
  change placeValuation v (V.map (algebraMap _ (RatFunc k))).c₄ ≤ 1
  rw [WeierstrassCurve.map_c₄]
  exact V.c₄.property

open WeierstrassCurve in
private theorem constant_valuation_eq_one {k : Type u} [Field k] (v : Place k) {a : k}
    (ha : a ≠ 0) : placeValuation v (RatFunc.C a) = 1 := by
  cases v with
  | none =>
    have h₀ : placeValuation (none : Place k) (RatFunc.C a) ≠ 0 :=
      (map_ne_zero _).2 (fun h => ha (RatFunc.C_injective (h.trans (map_zero _).symm)))
    have hl := infty_place_log (RatFunc.C a)
    rw [RatFunc.intDegree_C] at hl
    simpa only [hl, WithZero.exp_zero] using (WithZero.exp_log h₀).symm
  | some p =>
    change p.valuation (RatFunc k) (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C a)) = 1
    rw [p.valuation_of_algebraMap]
    exact p.intValuation_eq_one_iff.2 fun h => p.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 ha)))

open WeierstrassCurve in
private theorem additive_discOrder_ge_two_of_tame {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    (hd : 0 < discOrder v E) (hc : placeValuation v (minimalModel v E).c₄ < 1) :
    2 ≤ discOrder v E := by
  let W := minimalModel v E
  let w := placeValuation v
  have hn : (1728 : k) ≠ 0 := by
    rw [show (1728 : k) = 2^6 * 3^3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
  have hu : w (1728 : RatFunc k) = 1 := by
    simpa only [map_ofNat] using constant_valuation_eq_one v hn
  have hd' : w W.Δ < 1 := lt_of_le_of_ne
    (integral_discriminant_le_one (minimalModel_spec v E).2.1)
    (fun h => hd.ne' ((discOrder_eq_zero v E).2 h))
  have hs : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by
    linear_combination W.c_relation
  have hc₆ : w W.c₆ < 1 := by
    have hh : w (W.c₆ ^ 2) < 1 := by
      rw [hs]
      calc
        _ ≤ max (w (W.c₄ ^ 3)) (w (1728 * W.Δ)) := w.map_sub _ _
        _ < 1 := by
          rw [max_lt_iff, map_mul, hu, one_mul, map_pow]
          exact ⟨pow_lt_one₀ zero_le hc (by decide), hd'⟩
    by_contra! hbad
    rw [map_pow] at hh
    exact (not_lt_of_ge (one_le_pow₀ hbad)) hh
  have hbound (a : RatFunc k) (ha : w a < 1) : w a ≤ WithZero.exp (-1) := by
    exact valuation_le_exp_pred (n := 0) (by simpa only [WithZero.exp_zero] using ha)
  have hp (a : RatFunc k) (ha : w a < 1) (n : ℕ) (hn : 2 ≤ n) :
      w (a ^ n) ≤ WithZero.exp (-2) := by
    rw [map_pow]
    calc
      _ ≤ WithZero.exp (-1 : ℤ) ^ n := pow_le_pow_left₀ zero_le (hbound a ha) _
      _ ≤ WithZero.exp (-1 : ℤ) ^ 2 := by
        apply pow_le_pow_of_le_one zero_le _ hn
        rw [← WithZero.exp_zero, WithZero.exp_le_exp]
        norm_num
      _ = _ := by rw [pow_two, ← WithZero.exp_add]; rfl
  have hulp : w W.Δ ≤ WithZero.exp (-2) := by
    calc
      _ = w (1728 * W.Δ) := by rw [map_mul, hu, one_mul]
      _ = w (W.c₄ ^ 3 - W.c₆ ^ 2) := congrArg w W.c_relation
      _ ≤ max (w (W.c₄ ^ 3)) (w (W.c₆ ^ 2)) := w.map_sub _ _
      _ ≤ _ := max_le (hp _ hc 3 (by decide)) (hp _ hc₆ 2 (by decide))
  have hlog := (WithZero.log_le_iff_le_exp (minimalModel_discriminant_ne_zero v E)).2 hulp
  rw [← neg_le_neg_iff, ← discOrder_cast v E] at hlog
  omega

private theorem localConductor_of_tame {k : Type u} [Field k]
    (v : Place k) (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) :
    localConductor v E ≤ discOrder v E ∧
      (multiplicativePlace v E → localConductor v E = 1) := by
  classical
  have ht : localConductor v E = tameConductorExponent v E := by
    simp [localConductor, h₂, h₃]
  rw [ht]
  by_cases hd : discOrder v E = 0
  · constructor
    · simp [tameConductorExponent, (discOrder_eq_zero v E).1 hd, hd]
    · rintro ⟨hm, _⟩
      exact (hm.ne' hd).elim
  have hbad : placeValuation v (minimalModel v E).Δ ≠ 1 :=
    fun h => hd ((discOrder_eq_zero v E).2 h)
  by_cases hc : placeValuation v (minimalModel v E).c₄ = 1
  · have hpos : 1 ≤ discOrder v E := Nat.one_le_iff_ne_zero.2 hd
    simp only [tameConductorExponent, hbad, hc, if_false, if_true, implies_true, and_true]
    exact_mod_cast hpos
  · have hlt := lt_of_le_of_ne (integral_c4_le_one (minimalModel_spec v E).2.1) hc
    have hge := additive_discOrder_ge_two_of_tame v E h₂ h₃ (Nat.pos_of_ne_zero hd) hlt
    constructor
    · simp only [tameConductorExponent, hbad, hc, if_false]
      exact_mod_cast hge
    · rintro ⟨_, h⟩
      exact (hc h).elim

open WeierstrassCurve in
private theorem smallChar_largeDisc_bound {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (h : (2 : k) = 0 ∨ (3 : k) = 0) (hj : rationalDerivative E.j ≠ 0) :
    (23 : ℝ) / 24 * (∑' v, if multiplicativePlace v E ∧ 24 ≤ discOrder v E then
      (placeDegree v : ℝ) * (discOrder v E : ℝ) else 0) ≤
      (5 : ℝ) / 6 * ∑' v : Place k, (placeDegree v : ℝ) * (discOrder v E : ℝ) := by
  classical
  let F := rationalDerivative E.Δ / E.Δ
  have hF : F ≠ 0 := div_ne_zero (differential_disc_nonzero E h hj) E.isUnit_Δ.ne_zero
  have hJ : E.j ≠ 0 := by
    intro hh
    rw [hh, rationalDerivative_zero] at hj
    exact hj rfl
  let w v (x : RatFunc k) : ℝ := (WithZero.log (placeValuation v x) : ℤ)
  let d (v : Place k) : ℝ := (placeDegree v : ℝ) * (discOrder v E : ℝ)
  let b (v : Place k) : ℝ :=
    if multiplicativePlace v E ∧ 24 ≤ discOrder v E then d v else 0
  let f (v : Place k) : ℝ := (placeDegree v : ℝ) * (w v F - w v E.j / 6)
  have hd : Summable d := summable_of_finite_support ((discOrder_finiteSupport E).subset fun v hv => by
    contrapose! hv
    simp_all [d, Function.mem_support])
  have hb : Summable b := summable_of_finite_support
    (((discOrder_finiteSupport E).subset fun v hv => by
      contrapose! hv
      by_cases ht : multiplicativePlace v E ∧ 24 ≤ discOrder v E <;>
        simp_all [b, d, Function.mem_support]) : (Function.support b).Finite)
  have hf : HasSum f 0 := by
    have hh := (ratFunc_product_formula hF).sub ((ratFunc_product_formula hJ).div_const (6 : ℝ))
    have hhf : f = fun v => (placeDegree v : ℝ) * w v F -
        (placeDegree v : ℝ) * w v E.j / 6 := by
      funext v
      dsimp [f]
      ring
    rw [hhf]
    simpa only [zero_div, sub_zero] using hh
  have hloc (v : Place k) : f v ≤ (5 : ℝ) / 6 * d v - (23 : ℝ) / 24 * b v := by
    let z := placeValuation v
    obtain ⟨C,hC⟩ := (minimalModel_spec v E).1
    let W := C • E
    have hwd : (discOrder v E : ℝ) = -w v W.Δ := by
      rw [← Int.cast_natCast, discOrder_cast v E, hC, Int.cast_neg]
    have hr : rationalDerivative W.Δ / W.Δ = F := rationalDerivative_disc_ratio E C h
    have hwd₀ : W.Δ ≠ 0 := (C • E).isUnit_Δ.ne_zero
    have hD₀ : rationalDerivative W.Δ ≠ 0 := by
      intro hh
      rw [hh, zero_div] at hr
      exact hF hr.symm
    have hWJ : W.j = E.j := variableChange_j E C
    have hjr : W.j = W.c₄ ^ 3 / W.Δ := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, W.coe_Δ', div_eq_mul_inv, mul_comm]
    have hc₀ : W.c₄ ≠ 0 := by
      intro hh
      rw [hh, zero_pow (by decide), zero_div, hWJ] at hjr
      exact hJ hjr
    have hn (x : RatFunc k) (hx : x ≠ 0) : z x ≠ 0 := (map_ne_zero z).2 hx
    have hjlog : w v E.j = 3 * w v W.c₄ - w v W.Δ := by
      dsimp only [w]
      rw [← hWJ, hjr, map_div₀, map_pow, WithZero.log_div (pow_ne_zero 3 (hn _ hc₀)) (hn _ hwd₀),
        WithZero.log_pow, nsmul_eq_mul, Int.cast_sub, Int.cast_mul]
      norm_num [z]
    have hFlog : w v F = w v (rationalDerivative W.Δ) - w v W.Δ := by
      dsimp only [w]
      rw [← hr, map_div₀, WithZero.log_div (hn _ hD₀) (hn _ hwd₀), Int.cast_sub]
    have hvD : w v (rationalDerivative W.Δ) ≤ w v W.Δ + 1 := by
      have hh := (WithZero.log_le_log (hn _ hD₀) (mul_ne_zero WithZero.exp_ne_zero (hn _ hwd₀))).2
        (rationalDerivative_valuation_le v W.Δ)
      rw [WithZero.log_mul WithZero.exp_ne_zero (hn _ hwd₀), WithZero.log_exp] at hh
      change (↑(WithZero.log (z (rationalDerivative W.Δ))) : ℝ) ≤ ↑(WithZero.log (z W.Δ)) + 1
      exact_mod_cast (show _ ≤ _ + 1 by omega : (WithZero.log (z (rationalDerivative W.Δ)) : ℤ) ≤
        WithZero.log (z W.Δ) + 1)
    have hW : integralAt v W := by
      dsimp only [W]
      rw [← hC]
      exact (minimalModel_spec v E).2.1
    obtain ⟨β,hβ,he⟩ := integral_disc_derivative_factor v W hW h
    have hsq : z (rationalDerivative W.Δ) ^ 2 ≤ z W.c₄ := by
      change z (rationalDerivative W.Δ) ^ 2 ≤ _
      rw [← map_pow, he, map_mul, map_pow]
      exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hβ)
    have hv₄ : 2 * w v (rationalDerivative W.Δ) ≤ w v W.c₄ := by
      have hh := (WithZero.log_le_log (pow_ne_zero 2 (hn _ hD₀)) (hn _ hc₀)).2 hsq
      rw [WithZero.log_pow, nsmul_eq_mul] at hh
      change 2 * (↑(WithZero.log (z (rationalDerivative W.Δ))) : ℝ) ≤ ↑(WithZero.log (z W.c₄))
      exact_mod_cast hh
    by_cases hbv : multiplicativePlace v E ∧ 24 ≤ discOrder v E
    · have hc : w v W.c₄ = 0 := by
        dsimp only [w, W]
        rw [← hC, hbv.1.2, WithZero.log_one, Int.cast_zero]
      have h24 : (24 : ℝ) ≤ discOrder v E := by exact_mod_cast hbv.2
      have hi : w v F - w v E.j / 6 ≤ (5 / 6 - 23 / 24) * (discOrder v E : ℝ) := by
        linarith
      simp only [f, d, b, if_pos hbv]
      nlinarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (placeDegree v))]
    · have hi : w v F - w v E.j / 6 ≤ 5 / 6 * (discOrder v E : ℝ) := by linarith
      simp only [f, d, b, if_neg hbv]
      nlinarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (placeDegree v))]
  have hh := hf.summable.tsum_le_tsum hloc ((hd.mul_left _).sub (hb.mul_left _))
  rw [hf.tsum_eq, (hd.mul_left _).tsum_sub (hb.mul_left _), tsum_mul_left, tsum_mul_left] at hh
  linarith

open WeierstrassCurve in
private def pointGradientSize {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (W : WeierstrassCurve K) : W.toAffine.Point → Γ
  | .zero => 1
  | .some x y _ => if 1 < w x then 1 else
      max (w (tangentNumerator W x y)) (w (tangentDenominator W x y))

private theorem valuation_max_sub_mul {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (a b s : K) (hs : w s ≤ 1) :
    max (w (a - s * b)) (w b) = max (w a) (w b) := by
  have hsb : w (s * b) ≤ w b := by rw [map_mul]; exact mul_le_of_le_one_left' hs
  apply le_antisymm
  · exact max_le ((w.map_sub _ _).trans (max_le_max le_rfl hsb)) (le_max_right _ _)
  · have ha : a = (a - s * b) + s * b := by ring
    refine max_le ?_ (le_max_right _ _)
    conv_lhs => rw [ha]
    exact (w.map_add _ _).trans (max_le_max le_rfl hsb)

private theorem valuation_max_add_of_le {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (a b : K) (m : Γ) (hb : w b ≤ m) :
    max (w (a + b)) m = max (w a) m := by
  apply le_antisymm
  · exact max_le ((w.map_add _ _).trans (max_le_max le_rfl hb)) (le_max_right _ _)
  · have ha : a = a + b - b := by ring
    refine max_le ?_ (le_max_right _ _)
    conv_lhs => rw [ha]
    exact (w.map_sub _ _).trans (max_le_max le_rfl hb)

open WeierstrassCurve in
private theorem pointGradientSize_change {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (W : WeierstrassCurve K)
    {r s t : K} (hr : w r ≤ 1) (hs : w s ≤ 1) (Q : W.toAffine.Point) :
    pointGradientSize w (unitChange r s t • W) (changePointHom W (unitChange r s t) Q) =
      pointGradientSize w W Q := by
  cases Q with
  | zero => rfl
  | some x y h =>
    let C := unitChange r s t
    change (if 1 < w (changeX C x) then 1 else
      max (w (tangentNumerator (C • W) (changeX C x) (changeY C x y)))
        (w (tangentDenominator (C • W) (changeX C x) (changeY C x y)))) = _
    rw [change_tangentNumerator, change_tangentDenominator]
    have hu : (↑C.u⁻¹ : K) = 1 := rfl
    rw [hu, one_pow, one_pow, one_mul, one_mul]
    rw [valuation_max_sub_mul w _ _ C.s hs]
    have hx : changeX C x = x - r := by simp [C, unitChange, changeX]
    rw [hx]
    by_cases hp : 1 < w x
    · rw [w.map_sub_eq_of_lt_left (hr.trans_lt hp)]
      rfl
    · have hxr := (w.map_sub x r).trans (max_le (le_of_not_gt hp) hr)
      simp [pointGradientSize, hp, not_lt.mpr hxr]

open WeierstrassCurve in
private theorem pointGradientSize_eq_one_iff {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (V : WeierstrassCurve w.valuationSubring)
    (Q : (V.map (algebraMap _ K)).toAffine.Point) :
    pointGradientSize w _ Q = 1 ↔ smoothReductionAt w V Q := by
  cases Q with
  | zero => simp [pointGradientSize, smoothReductionAt]
  | some x y h =>
    by_cases hp : 1 < w x
    · simp [pointGradientSize, smoothReductionAt, hp]
    let A := w.valuationSubring
    let ι : A →+* K := algebraMap _ K
    let f : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue _
    let a : A := ⟨x, le_of_not_gt hp⟩
    let b : A := ⟨y, valuation_y_le_one w V (le_of_not_gt hp) h.1⟩
    have he : (V.map f).toAffine.Equation (f a) (f b) :=
      ((Affine.map_equation V.toAffine (f := ι) Subtype.val_injective a b).1 h.1).map f
    have hr : smoothReductionAt w V (.some x y h) ↔
        (V.map f).toAffine.Nonsingular (f a) (f b) := by
      constructor
      · rintro (hp' | ⟨a', b', ha', hb', hh⟩)
        · exact (hp hp').elim
        · have ha : a' = a := Subtype.ext ha'
          have hb : b' = b := Subtype.ext hb'
          simpa only [ha, hb] using hh
      · exact fun hh => Or.inr ⟨a,b,rfl,rfl,hh⟩
    rw [hr, tangent_nonsingular_iff, and_iff_right he, ← map_tangentNumerator,
      ← map_tangentDenominator, residue_ne_zero_iff_valuation_eq_one,
      residue_ne_zero_iff_valuation_eq_one]
    change pointGradientSize w _ (.some (ι a) (ι b) h) = 1 ↔ _
    have ha : ¬ 1 < w (ι a) := hp
    simp only [pointGradientSize, if_neg ha]
    change max (w (tangentNumerator (V.map ι) (ι a) (ι b)))
      (w (tangentDenominator (V.map ι) (ι a) (ι b))) = 1 ↔ _
    rw [← map_tangentNumerator, ← map_tangentDenominator]
    have hn := (tangentNumerator V a b).property
    have hd := (tangentDenominator V a b).property
    constructor
    · intro hm
      rcases max_cases (w (ι (tangentNumerator V a b))) (w (ι (tangentDenominator V a b))) with
          ⟨hh, _⟩ | ⟨hh, _⟩
      · exact Or.inl (hh.symm.trans hm)
      · exact Or.inr (hh.symm.trans hm)
    · rintro (hn' | hd')
      · exact le_antisymm (max_le hn hd) (by rw [← hn']; exact le_max_left _ _)
      · exact le_antisymm (max_le hn hd) (by rw [← hd']; exact le_max_right _ _)

open WeierstrassCurve in
private theorem valuation_duplication_eq_gradient_sq {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (W : WeierstrassCurve K) (hI : W.IsIntegral w.valuationSubring)
    {x y : K} (hx : w x ≤ 1) (h : W.toAffine.Equation x y) :
    max (w (duplicationNumerator W x)) (w (duplicationDenominator W x)) =
      max (w (tangentNumerator W x y)) (w (tangentDenominator W x y)) ^ 2 := by
  obtain ⟨V, rfl⟩ := hI.integral
  let ι : w.valuationSubring →+* K := algebraMap _ K
  let a : w.valuationSubring := ⟨x,hx⟩
  let W := V.map ι
  let n := tangentNumerator W x y
  let d := tangentDenominator W x y
  have hA : w (W.a₂ + 2*x) ≤ 1 := (V.a₂ + 2*a).property
  have hB : w W.a₁ ≤ 1 := V.a₁.property
  rw [duplicationNumerator_eq h, duplicationDenominator_eq h]
  change max (w (n^2 + W.a₁*n*d - (W.a₂ + 2*x)*d^2)) (w (d^2)) = max (w n) (w d) ^ 2
  rw [valuation_max_sub_mul w _ _ _ hA, map_pow]
  change max (w (n^2 + W.a₁*n*d)) (w d ^ 2) = max (w n) (w d) ^ 2
  rcases le_or_gt (w n) (w d) with hnd | hdn
  · have h1 : w (n^2) ≤ w d ^ 2 := by
      rw [map_pow]; exact pow_le_pow_left₀ zero_le hnd _
    have h2 : w (W.a₁*n*d) ≤ w d ^ 2 := by
      rw [map_mul, map_mul, pow_two]
      exact mul_le_mul' ((mul_le_of_le_one_left' hB).trans hnd) le_rfl
    rw [max_eq_right hnd, max_eq_right ((w.map_add _ _).trans (max_le h1 h2))]
  · have h2 : w (W.a₁*n*d) < w (n^2) := by
      rw [map_mul, map_mul, map_pow, pow_two]
      calc
        w W.a₁ * w n * w d ≤ w n * w d :=
          mul_le_mul' (mul_le_of_le_one_left' hB) le_rfl
        _ < w n * w n := mul_lt_mul_of_pos_left hdn (zero_le.trans_lt hdn)
    rw [w.map_add_eq_of_lt_left h2, map_pow, max_eq_left hdn.le,
      max_eq_left (pow_le_pow_left₀ zero_le hdn.le _)]

open WeierstrassCurve in
private theorem centered_b2_unit {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (W : WeierstrassCurve K) (hI : W.IsIntegral w.valuationSubring)
    (hc : w W.c₄ = 1) (h₃ : w W.a₃ < 1) (h₄ : w W.a₄ < 1) : w W.b₂ = 1 := by
  obtain ⟨V, rfl⟩ := hI.integral
  let A := w.valuationSubring
  let ι : A →+* K := algebraMap _ K
  let f : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue _
  have hr₃ : f V.a₃ = 0 := (IsLocalRing.residue_eq_zero_iff _).2 ((w.mem_maximalIdeal_iff).2 h₃)
  have hr₄ : f V.a₄ = 0 := (IsLocalRing.residue_eq_zero_iff _).2 ((w.mem_maximalIdeal_iff).2 h₄)
  change w (V.map ι).c₄ = 1 at hc
  rw [map_c₄ (f := ι)] at hc
  have hrc : f V.c₄ ≠ 0 := (residue_ne_zero_iff_valuation_eq_one w _).2 hc
  have hrc' : f V.c₄ = (f V.b₂)^2 := by
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₄, hr₃, hr₄]
  rw [hrc'] at hrc
  change w (V.map ι).b₂ = 1
  rw [map_b₂ (f := ι)]
  exact (residue_ne_zero_iff_valuation_eq_one w _).1 (fun h => hrc (by change f V.b₂ = 0 at h; simp [h]))

open WeierstrassCurve in
private theorem centered_discriminant_eq {K : Type*} [Field K]
    (W : WeierstrassCurve K) (h₆ : W.a₆ = 0) :
    W.Δ = -(W.b₂^2) * W.b₈ + W.b₄ * (-8 * W.b₄^2 + 9 * W.b₂ * W.a₃^2) -
      27 * W.a₃^4 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₆, h₆, mul_zero, add_zero]
  ring

open WeierstrassCurve in
private theorem centered_discriminant_of_a3_lt {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (W : WeierstrassCurve K) (hI : W.IsIntegral w.valuationSubring)
    (hb : w W.b₂ = 1) (h₆ : W.a₆ = 0) (h₄ : w W.a₄ < 1)
    (h₃₄ : w W.a₃ < w W.a₄) : w W.Δ = w W.a₄ ^ 2 := by
  obtain ⟨V, rfl⟩ := hI.integral
  let ι : w.valuationSubring →+* K := algebraMap _ K
  let W := V.map ι
  change w W.b₂ = 1 at hb
  change W.a₆ = 0 at h₆
  change w W.Δ = w W.a₄ ^ 2
  change w W.a₄ < 1 at h₄
  change w W.a₃ < w W.a₄ at h₃₄
  let m := w W.a₄
  have hm : 0 < m := zero_le.trans_lt h₃₄
  have hA : w W.a₁ ≤ 1 := V.a₁.property
  have hB : w W.a₂ ≤ 1 := V.a₂.property
  have h2 : w (2 : K) ≤ 1 := (2 : w.valuationSubring).property
  have h8 : w (8 : K) ≤ 1 := (8 : w.valuationSubring).property
  have h9 : w (9 : K) ≤ 1 := (9 : w.valuationSubring).property
  have h27 : w (27 : K) ≤ 1 := (27 : w.valuationSubring).property
  have hcc : w W.a₃ ^ 2 < m ^ 2 := pow_lt_pow_left₀ h₃₄ zero_le (by decide)
  have h1 : w (W.a₁ * W.a₃ * W.a₄) < m^2 := by
    rw [map_mul, map_mul, pow_two]
    exact mul_lt_mul_of_pos_right ((mul_le_of_le_one_left' hA).trans_lt h₃₄) hm
  have h2' : w (W.a₂ * W.a₃^2) < m^2 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' hB).trans_lt hcc
  have hval8 : w W.b₈ = m^2 := by
    have he : W.b₈ = - W.a₄^2 + (- (W.a₁ * W.a₃ * W.a₄) + W.a₂ * W.a₃^2) := by
      simp only [WeierstrassCurve.b₈, h₆, mul_zero, zero_add]
      ring
    rw [he, w.map_add_eq_of_lt_left, Valuation.map_neg, map_pow]
    rw [Valuation.map_neg, map_pow]
    exact ((w.map_add _ _).trans_eq (by rw [Valuation.map_neg])).trans_lt
      (max_lt_iff.mpr ⟨h1,h2'⟩)
  have hval4 : w W.b₄ ≤ m := by
    rw [WeierstrassCurve.b₄]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left' h2
    · rw [map_mul]; exact (mul_le_of_le_one_left' hA).trans h₃₄.le
  have hmass : w (-8 * W.b₄^2 + 9 * W.b₂ * W.a₃^2) ≤ m^2 := by
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, map_pow]
      exact (mul_le_of_le_one_left' h8).trans (pow_le_pow_left₀ zero_le hval4 _)
    · rw [map_mul, map_mul, hb, mul_one, map_pow]
      exact (mul_le_of_le_one_left' h9).trans hcc.le
  have hh : w (W.b₄ * (-8 * W.b₄^2 + 9 * W.b₂ * W.a₃^2)) < m^2 := by
    rw [map_mul]
    exact (mul_le_mul' hval4 hmass).trans_lt (mul_lt_mul_of_pos_right h₄ (pow_pos hm _) |>.trans_eq (one_mul _))
  have hh' : w (27 * W.a₃^4) < m^2 := by
    rw [map_mul, map_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    have hm2 : m^2 < 1 := pow_lt_one₀ zero_le h₄ (by decide)
    exact (mul_le_of_le_one_left' h27).trans_lt
      ((pow_le_pow_left₀ zero_le hcc.le 2).trans_lt
        (by rw [pow_two (m^2)]; exact mul_lt_of_lt_one_left (pow_pos hm 2) hm2))
  have hmain : w (-(W.b₂^2) * W.b₈) = m^2 := by simp [map_mul, map_pow, hb, hval8]
  have he := w.map_add_eq_of_lt_left (hmain.symm ▸ hh)
  rw [hmain] at he
  rw [centered_discriminant_eq W h₆, w.map_sub_eq_of_lt_left, he]
  rw [he]
  exact hh' 

open WeierstrassCurve in
private theorem flat_discriminant_recurrence {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (a b c : K) (ha : w a ≤ 1) (hb : w b ≤ 1) (hc : w c < 1)
    (hunit : w (a^2 + 4*b) = 1) :
    let D := WeierstrassCurve.Δ (⟨a,b,c,0,0⟩ : WeierstrassCurve K)
    max (w (a*b-c)) (w b ^ 2) * w c ^ 2 = max (w c ^ 2 * w c ^ 2) (w D) := by
  let A := w.valuationSubring
  let a₀ : A := ⟨a,ha⟩
  let b₀ : A := ⟨b,hb⟩
  let c₀ : A := ⟨c,hc.le⟩
  have h4 : w (4 : K) ≤ 1 := (4 : A).property
  let f := -(a^2 + 4*b)^2 * b + (a^3 + 36*a*b)*c - 27*c^2
  have hD : WeierstrassCurve.Δ (⟨a,b,c,0,0⟩ : WeierstrassCurve K) = f * c^2 := by
    simp only [f, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  dsimp only
  rw [hD, map_mul, map_pow]
  rw [max_mul_mul_right (w c ^ 2) (w f) (w c ^ 2)]
  apply congrArg (fun z : Γ => z * w c ^ 2)
  have hc2 : w c ^ 2 ≤ w c := by rw [pow_two]; exact mul_le_of_le_one_left' hc.le
  have hb2 : w b ^ 2 ≤ w b := by rw [pow_two]; exact mul_le_of_le_one_left' hb
  by_cases hbu : w b = 1
  · have h₀ : w (-(a^2 + 4*b)^2 * b) = 1 := by simp [map_mul, map_pow, hunit, hbu]
    have h₁ : w ((a^3 + 36*a*b)*c - 27*c^2) < 1 := by
      have h₃₆ : w (a^3 + 36*a*b) ≤ 1 := (a₀^3 + 36*a₀*b₀).property
      have h₂₇ : w (27 : K) ≤ 1 := (27 : A).property
      apply (w.map_sub _ _).trans_lt
      rw [max_lt_iff, map_mul, map_mul, map_pow]
      exact ⟨(mul_le_of_le_one_left' h₃₆).trans_lt hc,
        (mul_le_of_le_one_left' h₂₇).trans_lt (pow_lt_one₀ zero_le hc (by decide))⟩
    have hf : w f = 1 := by
      have he : f = -(a^2 + 4*b)^2 * b + ((a^3 + 36*a*b)*c - 27*c^2) := by dsimp [f]; ring
      rw [he, w.map_add_eq_of_lt_left (h₀.symm ▸ h₁), h₀]
    have hh : w (a*b-c) ≤ 1 := (a₀*b₀-c₀).property
    rw [hbu, one_pow, max_eq_right hh, hf, max_eq_right (pow_le_one₀ zero_le hc.le)]
  · have hbs : w b < 1 := lt_of_le_of_ne hb hbu
    have hau : w a = 1 := by
      have haux : w (4*b) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_left' h4).trans_lt hbs
      by_contra hn
      have hlt : w a < 1 := lt_of_le_of_ne ha hn
      have hsmall : w (a^2 + 4*b) < 1 := (w.map_add _ _).trans_lt
        (max_lt_iff.mpr ⟨by rw [map_pow]; exact pow_lt_one₀ zero_le hlt (by decide), haux⟩)
      exact hsmall.ne hunit
    let m := max (w b) (w c)
    have hm_b : w b ≤ m := le_max_left _ _
    have hm_c : w c ≤ m := le_max_right _ _
    have he : f = -a^3*(a*b-c) +
        (b^2*(-8*a^2-16*b) + b*c*(36*a) + c^2*(-27)) := by dsimp [f]; ring
    have h₁ : w (-8*a^2-16*b) ≤ 1 := (-8*a₀^2-16*b₀).property
    have h₂ : w (36*a) ≤ 1 := (36*a₀).property
    have h₃ : w (-27 : K) ≤ 1 := (-27 : A).property
    have herr : w (b^2*(-8*a^2-16*b) + b*c*(36*a) + c^2*(-27)) ≤ m^2 := by
      refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
      · rw [map_mul, map_pow]
        exact (mul_le_of_le_one_right' h₁).trans (pow_le_pow_left₀ zero_le hm_b _)
      · rw [map_mul, map_mul, pow_two]
        exact (mul_le_of_le_one_right' h₂).trans (mul_le_mul' hm_b hm_c)
      · rw [map_mul, map_pow]
        exact (mul_le_of_le_one_right' h₃).trans (pow_le_pow_left₀ zero_le hm_c _)
    have hf : max (w f) (m^2) = max (w (a*b-c)) (m^2) := by
      rw [he, valuation_max_add_of_le w _ _ _ herr, map_mul, Valuation.map_neg, map_pow,
        hau, one_pow, one_mul]
    rcases lt_trichotomy (w b) (w c) with hbc | hbc | hcb
    · have hm : m = w c := max_eq_right hbc.le
      have hd : w (a*b-c) = w c := by
        rw [w.map_sub_eq_of_lt_right]; rw [map_mul, hau, one_mul]; exact hbc
      rw [hm, hd, max_eq_left hc2] at hf
      rw [hd, max_eq_left ((pow_le_pow_left₀ zero_le hbc.le 2).trans hc2),
        max_comm (w c ^ 2), hf]
    · simpa only [m, hbc, max_self, max_comm (w c ^ 2)] using hf.symm
    · have hm : m = w b := max_eq_left hcb.le
      have hd : w (a*b-c) = w b := by
        rw [w.map_sub_eq_of_lt_left, map_mul, hau, one_mul]
        rw [map_mul, hau, one_mul]; exact hcb
      have hmc : w c ^ 2 < w b := hc2.trans_lt hcb
      have hf' : w f = w b := by
        rw [he, w.map_add_eq_of_lt_left, map_mul, Valuation.map_neg, map_pow, hau, one_pow, one_mul, hd]
        rw [map_mul, Valuation.map_neg, map_pow, hau, one_pow, one_mul, hd]
        exact herr.trans_lt (by rw [hm, pow_two]; exact mul_lt_of_lt_one_left (zero_le.trans_lt hcb) hbs)
      rw [hd, hf', max_eq_left hb2, max_eq_right hmc.le]

open WeierstrassCurve in
private theorem pointGradientSize_le_one {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (W : WeierstrassCurve K)
    (hI : W.IsIntegral w.valuationSubring) (Q : W.toAffine.Point) : pointGradientSize w W Q ≤ 1 := by
  obtain ⟨V,rfl⟩ := hI.integral
  cases Q with
  | zero => exact le_rfl
  | some x y h =>
    by_cases hp : 1 < w x
    · simp [pointGradientSize, hp]
    · let a : w.valuationSubring := ⟨x, le_of_not_gt hp⟩
      let b : w.valuationSubring := ⟨y, valuation_y_le_one w V (le_of_not_gt hp) h.1⟩
      simp only [pointGradientSize, if_neg hp]
      change max (w (tangentNumerator (V.map (algebraMap _ K)) (algebraMap _ K a) (algebraMap _ K b)))
        (w (tangentDenominator (V.map (algebraMap _ K)) (algebraMap _ K a) (algebraMap _ K b))) ≤ 1
      rw [← map_tangentNumerator, ← map_tangentDenominator]
      exact max_le (tangentNumerator V a b).property (tangentDenominator V a b).property

open WeierstrassCurve in
private theorem pointGradientSize_pos {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (W : WeierstrassCurve K)
    (Q : W.toAffine.Point) : 0 < pointGradientSize w W Q := by
  cases Q with
  | zero => exact zero_lt_one
  | some x y h =>
    by_cases hp : 1 < w x
    · simp [pointGradientSize, hp]
    simp only [pointGradientSize, if_neg hp]
    rcases ((tangent_nonsingular_iff W x y).1 h).2 with hn | hd
    · exact (zero_lt_iff.mpr ((map_ne_zero w).2 hn)).trans_le (le_max_left _ _)
    · exact (zero_lt_iff.mpr ((map_ne_zero w).2 hd)).trans_le (le_max_right _ _)

open WeierstrassCurve in
private theorem valuation_integral_disc {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (W : WeierstrassCurve K)
    (hI : W.IsIntegral w.valuationSubring) : w W.Δ ≤ 1 := by
  obtain ⟨V,rfl⟩ := hI.integral
  let ι : w.valuationSubring →+* K := algebraMap _ K
  change w (V.map ι).Δ ≤ 1
  rw [map_Δ (f := ι)]
  exact V.Δ.property

open WeierstrassCurve in
private theorem origin_gradientSize {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (W : WeierstrassCurve K) (h : W.toAffine.Nonsingular 0 0) :
    pointGradientSize w W (.some 0 0 h) = max (w W.a₄) (w W.a₃) := by
  simp [pointGradientSize, tangentNumerator, tangentDenominator]

open WeierstrassCurve in
private theorem flat_double_gradient {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (W : WeierstrassCurve K) (hI : W.IsIntegral w.valuationSubring)
    (h : W.toAffine.Nonsingular 0 0) (hb : w W.b₂ = 1) (h₃ : w W.a₃ < 1)
    (hn : W.a₃ ≠ 0) (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0) :
    pointGradientSize w W ((2 : ℕ) • Affine.Point.some 0 0 h) * w W.a₃ ^ 2 =
      max (w W.a₃ ^ 2 * w W.a₃ ^ 2) (w W.Δ) := by
  have ha : w W.a₁ ≤ 1 := by obtain ⟨V,rfl⟩ := hI.integral; exact V.a₁.property
  have ha₂ : w W.a₂ ≤ 1 := by obtain ⟨V,rfl⟩ := hI.integral; exact V.a₂.property
  obtain ⟨ht, he⟩ := origin_double_flat W h hn h₄
  have hn' : tangentNumerator W (-W.a₂) (W.a₁ * W.a₂ - W.a₃) =
      W.a₂ ^ 2 - W.a₁ * (W.a₁ * W.a₂ - W.a₃) := by simp only [tangentNumerator, h₄]; ring
  have hd' : tangentDenominator W (-W.a₂) (W.a₁ * W.a₂ - W.a₃) = W.a₁ * W.a₂ - W.a₃ := by
    simp only [tangentDenominator]; ring
  have hxp : ¬1 < w (-W.a₂) := by simpa only [Valuation.map_neg] using not_lt.mpr ha₂
  rw [he]
  simp only [pointGradientSize, if_neg hxp, hn', hd', valuation_max_sub_mul w _ _ _ ha, map_pow,
    max_comm (w W.a₂ ^ 2)]
  have hw : W = (⟨W.a₁,W.a₂,W.a₃,0,0⟩ : WeierstrassCurve K) := by ext <;> simp [h₄,h₆]
  have hD := congrArg WeierstrassCurve.Δ hw
  rw [hD]
  exact flat_discriminant_recurrence w _ _ _ ha ha₂ h₃ hb

open WeierstrassCurve in
private theorem centered_double_gradient {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (W : WeierstrassCurve K) (hI : W.IsIntegral w.valuationSubring)
    (h : W.toAffine.Nonsingular 0 0) (hc : w W.c₄ = 1)
    (h₃ : w W.a₃ < 1) (h₄ : w W.a₄ < 1) (h₆ : W.a₆ = 0) :
    let g := pointGradientSize w W (.some 0 0 h)
    pointGradientSize w W ((2 : ℕ) • Affine.Point.some 0 0 h) * g ^ 2 =
      max (g ^ 2 * g ^ 2) (w W.Δ) := by
  let P : W.toAffine.Point := .some 0 0 h
  have hg : pointGradientSize w W P = max (w W.a₄) (w W.a₃) := origin_gradientSize w W h
  change pointGradientSize w W ((2 : ℕ) • P) * pointGradientSize w W P ^ 2 =
    max (pointGradientSize w W P ^ 2 * pointGradientSize w W P ^ 2) (w W.Δ)
  have hb := centered_b2_unit w W hI hc h₃ h₄
  by_cases hlt : w W.a₃ < w W.a₄
  · rw [hg, max_eq_left hlt.le, centered_discriminant_of_a3_lt w W hI hb h₆ h₄ hlt]
    have h2 : w W.a₄ ^ 2 ≤ 1 := pow_le_one₀ zero_le h₄.le
    rw [max_eq_right (mul_le_of_le_one_left' h2)]
    suffices hg₂ : pointGradientSize w W ((2 : ℕ) • P) = 1 by rw [hg₂, one_mul]
    by_cases hz : W.a₃ = 0
    · have hneg : (0 : K) = W.toAffine.negY 0 0 := by simp [Affine.negY, hz]
      change pointGradientSize w W ((2 : ℕ) • Affine.Point.some 0 0 h) = 1
      rw [two_nsmul, Affine.Point.add_self_of_Y_eq hneg]
      rfl
    · obtain ⟨ht, hh⟩ := origin_double W h hz
      have hs : 1 < w (W.a₄ / W.a₃) := by
        rw [map_div₀]
        exact (one_lt_div₀ (zero_lt_iff.mpr ((map_ne_zero w).2 hz))).2 hlt
      have h₁ : w W.a₁ ≤ 1 := by obtain ⟨V,rfl⟩ := hI.integral; exact V.a₁.property
      have h₂ : w W.a₂ ≤ 1 := by obtain ⟨V,rfl⟩ := hI.integral; exact V.a₂.property
      have hx := addX_pole_of_slope w W h₁ h₂ (show w (0 : K) ≤ 1 by simp) (show w (0 : K) ≤ 1 by simp) hs
      change pointGradientSize w W ((2 : ℕ) • Affine.Point.some 0 0 h) = 1
      rw [hh]
      simp only [pointGradientSize, if_pos hx]
  · have hle := le_of_not_gt hlt
    have hn : W.a₃ ≠ 0 := by
      intro hz
      have hp := pointGradientSize_pos w W P
      rw [hg, max_eq_right hle, hz, map_zero] at hp
      exact (lt_irrefl 0) hp
    let s := W.a₄ / W.a₃
    let C := unitChange (0 : K) s 0
    let Z := C • W
    have hs : w s ≤ 1 := by
      rw [show s = W.a₄ / W.a₃ by rfl, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero w).2 hn))).2 hle
    have hI' : Z.IsIntegral w.valuationSubring := integral_unitChange w hI (by simp) hs (by simp)
    have h₃' : Z.a₃ = W.a₃ := by simp [Z,C,unitChange,variableChange_a₃]
    have h₄' : Z.a₄ = 0 := by
      simpa [Z,C,unitChange,variableChange_a₄, s] using sub_eq_zero.mpr (div_mul_cancel₀ W.a₄ hn).symm
    have h₆' : Z.a₆ = 0 := by simp [Z,C,unitChange,variableChange_a₆,h₆]
    have hc' : w Z.c₄ = 1 := (unitChange_c4 W 0 s 0).symm ▸ hc
    have hΔ' : Z.Δ = W.Δ := unitChange_disc W 0 s 0
    have hb' : w Z.b₂ = 1 :=
      centered_b2_unit w Z hI' hc' (h₃' ▸ h₃) (by simp [h₄'])
    have ht : Z.toAffine.Nonsingular 0 0 := by
      simpa only [Z, C, unitChange, changeX, changeY, sub_self, mul_zero, sub_zero] using
        change_affineNonsingular W C h
    have hp : changePointHom W C P = .some 0 0 ht := by
      change Affine.Point.some (changeX C 0) (changeY C 0 0) _ = _
      simp [C, unitChange, changeX, changeY]
    have hh := pointGradientSize_change w W (r := 0) (s := s) (t := 0)
      (by simp) hs ((2 : ℕ) • P)
    change pointGradientSize w Z (changePointHom W C ((2 : ℕ) • P)) = _ at hh
    rw [map_nsmul, hp] at hh
    rw [← hh, hg, max_eq_right hle, ← hΔ', ← h₃']
    exact flat_double_gradient w Z hI' ht hb' (h₃' ▸ h₃) (h₃' ▸ hn) h₄' h₆'

open WeierstrassCurve in
private theorem multiplicative_double_gradient {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (W : WeierstrassCurve K) (hI : W.IsIntegral w.valuationSubring)
    (hc : w W.c₄ = 1) (Q : W.toAffine.Point) :
    let g := pointGradientSize w W Q
    pointGradientSize w W ((2 : ℕ) • Q) * g ^ 2 = max (g ^ 2 * g ^ 2) (w W.Δ) := by
  obtain ⟨V,rfl⟩ := hI.integral
  let W := V.map (algebraMap _ K)
  change pointGradientSize w W ((2 : ℕ) • Q) * pointGradientSize w W Q ^ 2 =
    max (pointGradientSize w W Q ^ 2 * pointGradientSize w W Q ^ 2) (w W.Δ)
  by_cases hs : smoothReductionAt w V Q
  · have hQ := (pointGradientSize_eq_one_iff w V Q).2 hs
    have h₂ := (pointGradientSize_eq_one_iff w V _).2 (smoothReductionAt_duplication w V Q hs)
    change pointGradientSize w W Q = 1 at hQ
    change pointGradientSize w W ((2 : ℕ) • Q) = 1 at h₂
    rw [hQ, h₂, one_pow, one_mul, max_eq_left (valuation_integral_disc w W ⟨⟨V,rfl⟩⟩)]
  cases Q with
  | zero => exact (hs trivial).elim
  | some x y h =>
    let C := unitChange x 0 y
    let Z := C • W
    obtain ⟨hJ,h₃,h₄,h₆⟩ := centered_change w V h hs
    have hx : w x ≤ 1 := le_of_not_gt (fun hh => hs (Or.inl hh))
    have hQ' : Z.toAffine.Nonsingular 0 0 := by
      simpa only [Z, C, unitChange, changeX, changeY, sub_self, mul_zero, sub_zero] using
        change_affineNonsingular W C h
    let Q' : Z.toAffine.Point := .some 0 0 hQ'
    have hmap : changePointHom W C (.some x y h) = Q' := by
      change Affine.Point.some (changeX C x) (changeY C x y) _ = _
      simp [C, Z, Q', unitChange, changeX, changeY]
    have h1 := pointGradientSize_change w W (t := y) hx (by simp : w (0 : K) ≤ 1)
      (Affine.Point.some x y h)
    have h2 := pointGradientSize_change w W (t := y) hx (by simp : w (0 : K) ≤ 1)
      ((2 : ℕ) • Affine.Point.some x y h)
    change pointGradientSize w Z (changePointHom W C _) = _ at h1 h2
    rw [hmap] at h1
    let R : W.toAffine.Point := .some x y h
    change pointGradientSize w Z (changePointHom W C ((2 : ℕ) • R)) =
      pointGradientSize w W ((2 : ℕ) • R) at h2
    rw [map_nsmul] at h2
    change changePointHom W C R = Q' at hmap
    rw [hmap] at h2
    change pointGradientSize w W ((2 : ℕ) • R) * pointGradientSize w W R ^ 2 =
      max (pointGradientSize w W R ^ 2 * pointGradientSize w W R ^ 2) (w W.Δ)
    change pointGradientSize w Z Q' = pointGradientSize w W R at h1
    have hc' : w Z.c₄ = 1 := (unitChange_c4 W x 0 y).symm ▸ hc
    have hΔ' : Z.Δ = W.Δ := unitChange_disc W x 0 y
    rw [← h1, ← h2, ← hΔ']
    exact centered_double_gradient w Z hJ hQ' hc' h₃ h₄ h₆

open WeierstrassCurve in
private noncomputable def foldedGradient {k : Type u} [Field k]
    (v : Place k) (W : WeierstrassCurve (RatFunc k)) (Q : W.toAffine.Point) : ℝ :=
  -((WithZero.log (pointGradientSize (placeValuation v) W Q) : ℤ) : ℝ)

open WeierstrassCurve in
private theorem foldedGradient_nonneg {k : Type u} [Field k]
    (v : Place k) (W : WeierstrassCurve (RatFunc k))
    (hI : W.IsIntegral (placeValuation v).valuationSubring) (Q : W.toAffine.Point) :
    0 ≤ foldedGradient v W Q := by
  have hg := pointGradientSize_pos (placeValuation v) W Q
  have hh := (WithZero.log_le_log hg.ne' one_ne_zero).2 (pointGradientSize_le_one _ _ hI Q)
  rw [WithZero.log_one] at hh
  exact neg_nonneg.mpr (by exact_mod_cast hh)

open WeierstrassCurve in
private theorem pointDefect_eq_twice_foldedGradient {k : Type u} [Field k]
    (v : Place k) (W : WeierstrassCurve (RatFunc k))
    (hI : W.IsIntegral (placeValuation v).valuationSubring) (Q : W.toAffine.Point) :
    pointDuplicationDefect v W Q = 2 * foldedGradient v W Q := by
  let w := placeValuation v
  cases Q with
  | zero => simp [pointDuplicationDefect, foldedGradient, pointGradientSize]
  | some x y h =>
    unfold pointDuplicationDefect localDuplicationDefect localPoleDegree foldedGradient
    change 4 * (↑(WithZero.log (max (w x) 1)) : ℝ) -
        ↑(WithZero.log (max (w (duplicationNumerator W x)) (w (duplicationDenominator W x)))) =
      2 * (- (↑(WithZero.log (pointGradientSize w W (.some x y h))) : ℝ))
    by_cases hp : 1 < w x
    · obtain ⟨hn,hd⟩ := valuation_duplication_of_pole w W hI x hp
      have hm : max (w (duplicationNumerator W x)) (w (duplicationDenominator W x)) = w x ^ 4 :=
        (max_eq_left (hn ▸ hd.le)).trans hn
      rw [hm, max_eq_left hp.le, WithZero.log_pow]
      simp only [pointGradientSize, if_pos hp, WithZero.log_one, Int.cast_zero, neg_zero, mul_zero,
        nsmul_eq_mul, Int.cast_mul]
      norm_num
    · rw [max_eq_right (le_of_not_gt hp), WithZero.log_one, Int.cast_zero, mul_zero, zero_sub,
        valuation_duplication_eq_gradient_sq w W hI (le_of_not_gt hp) h.1, WithZero.log_pow]
      simp only [pointGradientSize, if_neg hp, nsmul_eq_mul, Int.cast_mul]
      ring

open WeierstrassCurve in
private theorem foldedGradient_double {k : Type u} [Field k]
    (v : Place k) (W : WeierstrassCurve (RatFunc k)) [W.IsElliptic]
    (hI : W.IsIntegral (placeValuation v).valuationSubring)
    (hc : placeValuation v W.c₄ = 1) (Q : W.toAffine.Point) :
    foldedGradient v W ((2 : ℕ) • Q) =
      min (2 * foldedGradient v W Q)
        (- (↑(WithZero.log (placeValuation v W.Δ)) : ℝ) - 2 * foldedGradient v W Q) := by
  let w := placeValuation v
  let a := pointGradientSize w W Q
  let b := pointGradientSize w W ((2 : ℕ) • Q)
  let z := w W.Δ
  have ha : a ≠ 0 := (pointGradientSize_pos w W Q).ne'
  have hb : b ≠ 0 := (pointGradientSize_pos w W _).ne'
  have hz : z ≠ 0 := (map_ne_zero w).2 W.isUnit_Δ.ne_zero
  have h := multiplicative_double_gradient w W hI hc Q
  change b * a^2 = max (a^2*a^2) z at h
  have he : WithZero.log (max (a^2*a^2) z) =
      max (2 * (2 * WithZero.log a)) (WithZero.log z) := by
    have hp : WithZero.log (a^2*a^2) = 2 * (2 * WithZero.log a) := by
      rw [WithZero.log_mul (pow_ne_zero _ ha) (pow_ne_zero _ ha), WithZero.log_pow]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rcases le_total (a^2*a^2) z with h₁ | h₁
    · have hl := (WithZero.log_le_log (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ ha)) hz).2 h₁
      rw [hp] at hl
      rw [max_eq_right h₁, max_eq_right hl]
    · have hl := (WithZero.log_le_log hz (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ ha))).2 h₁
      rw [hp] at hl
      rw [max_eq_left h₁, max_eq_left hl, hp]
  have hl := congrArg (fun x : WithZero (Multiplicative ℤ) => WithZero.log x) h
  rw [WithZero.log_mul hb (pow_ne_zero _ ha), WithZero.log_pow, he, nsmul_eq_mul, Nat.cast_ofNat] at hl
  let A : ℝ := (WithZero.log a : ℤ)
  let B : ℝ := (WithZero.log b : ℤ)
  let D : ℝ := (WithZero.log z : ℤ)
  have hl' : B + 2 * A = max (2 * (2 * A)) D := by
    have heq := congrArg (Int.cast : ℤ → ℝ) hl
    push_cast at heq
    exact heq
  show -B = min (2 * (-A)) (-D - 2 * (-A))
  rcases le_total (2 * (2 * A)) D with hh | hh
  · rw [max_eq_right hh] at hl'
    rw [min_eq_right (by linarith)]
    linarith
  · rw [max_eq_left hh] at hl'
    rw [min_eq_left (by linarith)]
    linarith

private theorem nodalCorrection_step (d r : ℝ) (hd : 0 < d) :
    let C := fun s => s * (d - s) / (2 * d)
    C r = (2 * r) / 8 + C (min (2 * r) (d - 2 * r)) / 4 := by
  dsimp
  rcases le_total (2 * r) (d - 2 * r) with h | h
  · rw [min_eq_left h]
    field_simp [hd.ne']
    <;> ring
  · rw [min_eq_right h]
    field_simp [hd.ne']
    <;> ring

open WeierstrassCurve in
private theorem multiplicativeLocalHeight_formula {k : Type u} [Field k]
    (v : Place k) (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (C : WeierstrassCurve.VariableChange (RatFunc k)) (hC : minimalModel v E = C • E)
    (hm : multiplicativePlace v E) {x y : RatFunc k} {h : E.toAffine.Nonsingular x y} :
    let d : ℝ := discOrder v E
    let r : ℝ := foldedGradient v (C • E) (changePointHom E C (.some x y h))
    normalizedLocalHeight v E (.some x y h) =
      localPoleDegree v (changeX C x) / 2 + d / 12 - r * (d - r) / (2 * d) := by
  let W := C • E
  let P : E.toAffine.Point := .some x y h
  let d : ℝ := discOrder v E
  let S (n : ℕ) := (2 ^ n : ℕ) • P
  let r (n : ℕ) := foldedGradient v W (changePointHom E C (S n))
  let e (n : ℕ) := changedPointDefect v E C (S n)
  let a (n : ℕ) := 2 * (r n * (d - r n) / (2 * d))
  have hd : 0 < d := by dsimp [d]; exact_mod_cast hm.1
  have hI : W.IsIntegral (placeValuation v).valuationSubring :=
    (integralAt_iff v W).1 (show integralAt v (C • E) from hC ▸ (minimalModel_spec v E).2.1)
  have hc : placeValuation v W.c₄ = 1 := by dsimp [W]; rw [← hC]; exact hm.2
  have hΔ : -(↑(WithZero.log (placeValuation v W.Δ)) : ℝ) = d := by
    dsimp only [W, d]
    rw [← hC, ← Int.cast_neg, ← discOrder_cast]
    norm_cast
  have hr₀ (n : ℕ) : 0 ≤ r n := foldedGradient_nonneg v W hI _
  have he (n : ℕ) : e n = 2 * r n := by
    rw [show e n = changedPointDefect v E C (S n) by rfl, changedPointDefect_eq_map]
    exact pointDefect_eq_twice_foldedGradient v W hI _
  have hb (n : ℕ) : |e n| ≤ d := by
    obtain ⟨h₀, h₁⟩ := changedPointDefect_minimal_bounds v E C hC (S n)
    change 0 ≤ e n at h₀
    rw [abs_of_nonneg h₀]
    exact h₁
  have hr₁ (n : ℕ) : 2 * r n ≤ d := by
    have hh := hb n
    rw [he, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hr₀ n))] at hh
    exact hh
  have hrec (n : ℕ) : a (n + 1) = 4 * a n - e n := by
    have hS : S (n + 1) = (2 : ℕ) • S n := by simp [S, pow_succ, mul_nsmul]
    have hr : r (n + 1) = min (2 * r n) (d - 2 * r n) := by
      rw [show r (n + 1) = foldedGradient v W (changePointHom E C (S (n + 1))) by rfl,
        hS, map_nsmul, foldedGradient_double v W hI hc, hΔ]
    have hh := nodalCorrection_step d (r n) hd
    dsimp only at hh
    rw [← hr] at hh
    rw [he]
    dsimp only [a]
    linarith
  have hBound (n : ℕ) : |a n| ≤ d := by
    have h0 := hr₀ n
    have h1 := hr₁ n
    have hsub : 0 ≤ d - r n := by linarith
    have ha0 : 0 ≤ a n := by dsimp only [a]; positivity
    rw [abs_of_nonneg ha0]
    change 2 * (r n * (d - r n) / (2 * d)) ≤ d
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left (show d - r n ≤ d by linarith) h0,
      mul_nonneg (show 0 ≤ d - r n by linarith) (le_of_lt hd)]
  have ht := doublingNormalized_tendsto hrec hb
  have hzero : Filter.Tendsto (fun n => a n / (2 * (4 : ℝ) ^ n)) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun n => (d / 2) * ((4 : ℝ)⁻¹) ^ n)
    · intro n
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (4 : ℝ) ^ n)]
      calc
        |a n| / (2 * (4 : ℝ) ^ n) ≤ d / (2 * (4 : ℝ) ^ n) :=
          div_le_div_of_nonneg_right (hBound n) (by positivity)
        _ = _ := by rw [inv_pow]; ring
    · simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (4 : ℝ)⁻¹)
          (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul (d / 2)
  have hsum : a 0 / 2 - ∑' n, e n / (2 * (4 : ℝ) ^ (n + 1)) = 0 :=
    tendsto_nhds_unique ht hzero
  dsimp only
  rw [minimalLocalHeight_formula v E C hC]
  change localPoleDegree v (changeX C x) / 2 + d / 12 -
    (∑' n, e n / (2 * (4 : ℝ) ^ (n + 1))) =
      localPoleDegree v (changeX C x) / 2 + d / 12 -
        foldedGradient v W (changePointHom E C P) *
          (d - foldedGradient v W (changePointHom E C P)) / (2*d)
  have h0 : a 0 / 2 = foldedGradient v W (changePointHom E C P) *
      (d - foldedGradient v W (changePointHom E C P)) / (2*d) := by
    simp only [a, r, S, pow_zero, one_nsmul]
    ring
  linarith

private def splitNodalCurve {K : Type*} [Zero K] (A a : K) : WeierstrassCurve K :=
  ⟨A, 0, 0, 0, a⟩

private theorem splitNodalEquation {K : Type*} [Field K] {A a x y : K} :
    (splitNodalCurve A a).toAffine.Equation x y ↔ y ^ 2 + A*x*y = x^3 + a := by
  simp [WeierstrassCurve.Affine.equation_iff, splitNodalCurve]

private theorem valuation_split_y_small {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A a x y : K}
    (hA : w A = 1) (ha : w a < 1) (hx : w x < 1)
    (h : y ^ 2 + A*x*y = x^3 + a) : w y < 1 := by
  by_contra! hy
  have hxy : w (A*x*y) < w (y^2) := by
    rw [map_mul, map_mul, hA, one_mul, map_pow, pow_two]
    exact mul_lt_mul_of_pos_right (hx.trans_le hy) (zero_lt_one.trans_le hy)
  have hv : w (y ^ 2 + A*x*y) < 1 := by
    rw [h]
    exact (w.map_add _ _).trans_lt (max_lt_iff.mpr
      ⟨by rw [map_pow]; exact pow_lt_one₀ zero_le hx (by decide), ha⟩)
  rw [w.map_add_eq_of_lt_left hxy, map_pow] at hv
  exact (one_le_pow₀ hy).not_gt hv

private theorem valuation_split_factor_max {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A x y z : K}
    (hA : w A = 1) (hz : w z < 1) :
    max (w (y - x*z)) (w (y + x*(A+z))) = max (w x) (w y) := by
  have hA' : w (A+z) = 1 := by rw [w.map_add_eq_of_lt_left (hA ▸ hz), hA]
  have h2 : w (2 : K) ≤ 1 := ((2 : w.valuationSubring)).property
  have hA'' : w (A+2*z) = 1 := by
    rw [w.map_add_eq_of_lt_left _, hA]
    rw [map_mul, hA]
    exact (mul_le_of_le_one_left' h2).trans_lt hz
  let U := y - x*z
  let V := y + x*(A+z)
  have hx : w x ≤ max (w V) (w U) := by
    have he : V-U = x*(A+2*z) := by dsimp [U,V]; ring
    simpa only [he, map_mul, hA'', mul_one] using w.map_sub V U
  have hxz : w (x*z) ≤ w x := by rw [map_mul]; exact mul_le_of_le_one_right' hz.le
  apply le_antisymm
  · apply max_le
    · exact (w.map_sub _ _).trans (max_le (le_max_right _ _) (hxz.trans (le_max_left _ _)))
    · exact (w.map_add _ _).trans (max_le (le_max_right _ _)
        (by rw [map_mul,hA',mul_one]; exact le_max_left _ _))
  · rw [max_comm (w U) (w V)]
    apply max_le hx
    have he : y = U+x*z := by dsimp [U]; ring
    conv_lhs => rw [he]
    exact (w.map_add _ _).trans (max_le (le_max_right _ _) (hxz.trans hx))

private theorem split_factor_mul {K : Type*} [Field K] {A a x y z : K}
    (h : y ^ 2 + A*x*y = x^3 + a) (hz : z^2 + A*z = x) :
    (y - x*z) * (y + x*(A+z)) = a := by
  linear_combination h - x^2 * hz

private theorem valuation_split_tangent_max {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A x y : K}
    (hA : w A = 1) (hx : w x < 1) :
    max (w (3*x^2-A*y)) (w (2*y+A*x)) = max (w x) (w y) := by
  let N := 3*x^2-A*y
  let D := 2*y+A*x
  let R := max (w N) (w D)
  have h2 : w (2 : K) ≤ 1 := ((2 : w.valuationSubring)).property
  have h3 : w (3 : K) ≤ 1 := ((3 : w.valuationSubring)).property
  have h6 : w (6 : K) ≤ 1 := ((6 : w.valuationSubring)).property
  have hx2 : w (3*x^2) ≤ w x := by
    rw [map_mul,map_pow,pow_two]
    exact (mul_le_of_le_one_left' h3).trans (mul_le_of_le_one_right' hx.le)
  have hAx : w (A*x) = w x := by rw [map_mul,hA,one_mul]
  have hAy : w (A*y) = w y := by rw [map_mul,hA,one_mul]
  have h2y : w (2*y) ≤ w y := by rw [map_mul]; exact mul_le_of_le_one_left' h2
  have hcoef : w (A^2+6*x) = 1 := by
    have h₁ : w (A^2) = 1 := by rw [map_pow,hA,one_pow]
    have h₂ : w (6*x) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_left' h6).trans_lt hx
    rw [w.map_add_eq_of_lt_left (h₁ ▸ h₂), h₁]
  have hxR : w x ≤ R := by
    have he : A*D+2*N = (A^2+6*x)*x := by dsimp [N,D]; ring
    have hleft : w (A*D) ≤ R := by rw [map_mul,hA,one_mul]; exact le_max_right _ _
    have hright : w (2*N) ≤ R := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' h2).trans (le_max_left _ _)
    have hh := (w.map_add (A*D) (2*N)).trans (max_le hleft hright)
    rwa [he,map_mul,hcoef,one_mul] at hh
  have hyR : w y ≤ R := by
    have he : A*y = 3*x^2-N := by dsimp [N]; ring
    rw [← hAy,he]
    exact (w.map_sub _ _).trans (max_le (hx2.trans hxR) (le_max_left _ _))
  apply le_antisymm
  · exact max_le ((w.map_sub _ _).trans (max_le (hx2.trans (le_max_left _ _))
      (hAy ▸ le_max_right _ _))) ((w.map_add _ _).trans
        (max_le (h2y.trans (le_max_right _ _)) (hAx ▸ le_max_left _ _)))
  · exact max_le hxR hyR

private theorem valuation_split_tangent_unit {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A a x y : K}
    (hA : w A = 1) (ha : w a < 1) (hx : w x = 1) (hy : w y ≤ 1)
    (h : y ^ 2 + A*x*y = x^3 + a) :
    max (w (3*x^2-A*y)) (w (2*y+A*x)) = 1 := by
  let N := 3*x^2-A*y
  let D := 2*y+A*x
  have h2 : w (2 : K) ≤ 1 := ((2 : w.valuationSubring)).property
  have h3 : w (3 : K) ≤ 1 := ((3 : w.valuationSubring)).property
  have hn : w N ≤ 1 := by
    apply (w.map_sub _ _).trans
    rw [max_le_iff, map_mul, map_pow, hx, one_pow, mul_one, map_mul, hA, one_mul]
    exact ⟨h3,hy⟩
  have hd : w D ≤ 1 := by
    apply (w.map_add _ _).trans
    rw [max_le_iff, map_mul, map_mul, hA, hx, mul_one]
    exact ⟨mul_le_one₀ h2 zero_le hy, le_rfl⟩
  apply le_antisymm (max_le hn hd)
  by_contra! H
  rw [max_lt_iff] at H
  have he : x^3 = x*N-y*D+2*a := by
    dsimp [N,D]
    linear_combination 2*h
  have hnx : w (x*N) < 1 := by rw [map_mul,hx,one_mul]; exact H.1
  have hdy : w (y*D) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_left' hy).trans_lt H.2
  have h2a : w (2*a) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_left' h2).trans_lt ha
  have hfin : w (x^3) < 1 := by
    rw [he]
    exact (w.map_add _ _).trans_lt (max_lt_iff.mpr
      ⟨(w.map_sub _ _).trans_lt (max_lt_iff.mpr ⟨hnx,hdy⟩), h2a⟩)
  simpa [map_pow,hx] using hfin

private theorem exists_valuation_extension {K L Γ : Type*} [Field K] [Field L]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (f : K →+* L) :
    ∃ A : ValuationSubring L, w.IsEquiv (A.valuation.comap f) := by
  let B := w.valuationSubring
  let g : B →+* L := f.comp B.toSubring.subtype
  obtain ⟨A, hg, hlocal⟩ := IsLocalRing.exists_factor_valuationRing g
  let g' := g.codRestrict A.toSubring hg
  letI : IsLocalHom g' := hlocal
  refine ⟨A, Valuation.isEquiv_of_val_le_one fun x => ?_⟩
  change w x ≤ 1 ↔ A.valuation (f x) ≤ 1
  rw [A.valuation_le_one_iff]
  refine ⟨fun h => hg ⟨x,h⟩, fun h => ?_⟩
  by_contra! hx
  have hinv : w x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
  let b : B := ⟨x⁻¹,hinv.le⟩
  have hnu : ¬ IsUnit b := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr hinv
  have hun : IsUnit (g' b) := by
    apply IsUnit.of_mul_eq_one (⟨f x,h⟩ : A)
    apply Subtype.ext
    change f x⁻¹ * f x = (1 : L)
    rw [← map_mul, inv_mul_cancel₀ (fun hx₀ => by simpa [hx₀] using hx), map_one]
  exact hnu (IsUnit.of_map g' b hun)

open Polynomial in
private theorem valuation_exists_small_cubic_root {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {a b c d : K}
    (ha : w a ≤ 1) (hb : w b ≤ 1) (hc : w c = 1) (hd : w d < 1) :
    ∃ z : K, w z < 1 ∧ a*z^3+b*z^2+c*z+d = 0 := by
  classical
  by_cases hd0 : d = 0
  · exact ⟨0, by simp, by simp [hd0]⟩
  let P : Cubic K := ⟨1,c,b*d,a*d^2⟩
  let p := P.toPoly
  have hdeg : p.natDegree = 3 := P.natDegree_of_a_ne_zero one_ne_zero
  have hp : p.Monic := by
    rw [Monic, leadingCoeff, hdeg]
    exact P.coeff_eq_a
  have hp0 : p ≠ 0 := hp.ne_zero
  have hnext : p.nextCoeff = c := by
    rw [nextCoeff_of_natDegree_pos (by simp [hdeg]),hdeg]
    exact P.coeff_eq_b
  have hsum : p.roots.sum = -c := by
    have he := (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp
    rw [hnext] at he
    linear_combination he
  have hex : ∃ u ∈ p.roots, 1 ≤ w u := by
    by_contra! hn
    have haux (s : Multiset K) (hs : ∀ u ∈ s, w u < 1) : w s.sum < 1 := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons u s ih =>
        rw [Multiset.sum_cons]
        exact (w.map_add _ _).trans_lt (max_lt_iff.mpr
          ⟨hs u (Multiset.mem_cons_self _ _), ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))⟩)
    have hh := haux p.roots hn
    rw [hsum, Valuation.map_neg, hc] at hh
    exact (lt_irrefl _ hh)
  obtain ⟨u,hu,hu1⟩ := hex
  have hu0 : u ≠ 0 := fun e => by simpa [e] using hu1
  have he : u^3+c*u^2+(b*d)*u+a*d^2 = 0 := by
    have ht : p.eval u = 0 := (mem_roots hp0).mp hu
    simpa [p,P,Cubic.toPoly, mul_assoc] using ht
  have hb' : w (b*d) ≤ 1 := by rw [map_mul]; exact mul_le_one₀ hb zero_le hd.le
  have ha' : w (a*d^2) ≤ 1 := by
    rw [map_mul,map_pow]
    exact mul_le_one₀ ha zero_le (pow_le_one₀ zero_le hd.le)
  have hu' : w u = 1 := by
    apply le_antisymm _ hu1
    by_contra! H
    have hu23 : w u ^ 2 < w u ^ 3 := by
      rw [pow_succ (w u) 2]
      exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans H) _) H
    have hv : w (c*u^2+(b*d)*u+a*d^2) < w (u^3) := by
      rw [map_pow]
      refine (w.map_add _ _).trans_lt (max_lt_iff.mpr ⟨(w.map_add _ _).trans_lt
        (max_lt_iff.mpr ⟨?_,?_⟩), ha'.trans_lt (H.trans_le ?_)⟩)
      · rwa [map_mul,map_pow,hc,one_mul]
      · rw [map_mul]
        exact (mul_le_of_le_one_left' hb').trans_lt ((le_self_pow₀ H.le (by decide : 2 ≠ 0)).trans_lt hu23)
      · exact le_self_pow₀ H.le (by decide)
    have Hzero : u^3+(c*u^2+(b*d)*u+a*d^2) = 0 := by linear_combination he
    have hh := w.map_add_eq_of_lt_left hv
    rw [Hzero, map_zero] at hh
    exact (map_ne_zero w).2 (pow_ne_zero 3 hu0) hh.symm
  refine ⟨d/u, by rw [map_div₀,hu',div_one]; exact hd, ?_⟩
  field_simp
  linear_combination d * he

private theorem valuation_exists_small_tangent_root {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A x : K}
    (hA : w A = 1) (hx : w x < 1) :
    ∃ z : K, w z < 1 ∧ z^2 + A*z = x := by
  obtain ⟨z,hz,he⟩ := valuation_exists_small_cubic_root w
    (a := 0) (b := 1) (c := A) (d := -x) (by simp) (by simp) hA (by simpa using hx)
  exact ⟨z,hz,by linear_combination he⟩

private theorem valuation_branch_difference {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A x x' s s' : K}
    (hA : w A = 1) (hx : w x < 1) (hs : w s < 1) (hs' : w s' < 1)
    (h : s^2+A*s = x) (h' : s'^2+A*s' = x') :
    w (x*s-x'*s') ≤ max (w x) (w s') * w (x-x') := by
  have hc : w (A+(s+s')) = 1 := by
    rw [w.map_add_eq_of_lt_left _, hA]
    rw [hA]
    exact (w.map_add _ _).trans_lt (max_lt_iff.mpr ⟨hs,hs'⟩)
  have he : x-x' = (A+(s+s'))*(s-s') := by linear_combination h' - h
  have hv : w (s-s') = w (x-x') := by rw [he,map_mul,hc,one_mul]
  have he' : x*s-x'*s' = x*(s-s') + s'*(x-x') := by ring
  rw [he',← max_mul_mul_right]
  exact (w.map_add _ _).trans (max_le_max
    (by rw [map_mul,hv]) (by rw [map_mul]))

private theorem valuation_affine_branch_isometry {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A n m c b z z' s s' : K}
    (hA : w A = 1) (hn : w n ≤ 1) (hm : w m = 1)
    (hx : w (n*z+c) < 1) (hs : w s < 1) (hs' : w s' < 1)
    (h : s^2+A*s = n*z+c) (h' : s'^2+A*s' = n*z'+c) :
    w ((m*z+b-(n*z+c)*s) - (m*z'+b-(n*z'+c)*s')) = w (z-z') := by
  by_cases he : z = z'
  · subst z'
    have hh := valuation_branch_difference w hA hx hs hs' h h'
    simp only [sub_self, map_zero, mul_zero, le_zero_iff, map_eq_zero] at hh
    rw [show m*z+b-(n*z+c)*s - (m*z+b-(n*z+c)*s') =
        -((n*z+c)*s-(n*z+c)*s') by ring, hh]
    simp
  have hbound := valuation_branch_difference w hA hx hs hs' h h'
  have hh : (n*z+c)-(n*z'+c) = n*(z-z') := by ring
  rw [hh, map_mul] at hbound
  have hsmall : w ((n*z+c)*s-(n*z'+c)*s') < w (m*(z-z')) := by
    rw [map_mul,hm,one_mul]
    refine hbound.trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr ((map_ne_zero w).2 (sub_ne_zero.mpr he)))
      ((mul_le_of_le_one_right' hn).trans_lt (max_lt_iff.mpr ⟨hx,hs'⟩))
  rw [show m*z+b-(n*z+c)*s-(m*z'+b-(n*z'+c)*s') =
      m*(z-z') - ((n*z+c)*s-(n*z'+c)*s') by ring,
    w.map_sub_eq_of_lt_left hsmall, map_mul, hm, one_mul]

private theorem valuation_affine_branch_zero {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A n m c b : K}
    (hA : w A = 1) (hn : w n ≤ 1) (hm : w m = 1)
    (hc : w c < 1) (hb : w b < 1) :
    ∃ z s : K, w z < 1 ∧ w s < 1 ∧ s^2+A*s = n*z+c ∧
      m*z+b = (n*z+c)*s := by
  have ha : w (-n) ≤ 1 := by simpa using hn
  have hb' : w (m-n*A) ≤ 1 := (w.map_sub _ _).trans (max_le hm.le
    (by rw [map_mul,hA,mul_one]; exact hn))
  have hc' : w (m*A) = 1 := by rw [map_mul,hm,hA,mul_one]
  have hd : w (n*b-m*c) < 1 := (w.map_sub _ _).trans_lt (max_lt_iff.mpr
    ⟨by rw [map_mul]; exact (mul_le_of_le_one_left' hn).trans_lt hb,
      by rw [map_mul,hm,one_mul]; exact hc⟩)
  obtain ⟨s,hs,he⟩ := valuation_exists_small_cubic_root w ha hb' hc' hd
  have hm₀ : m ≠ 0 := fun h => by simpa [h] using hm
  let x := s^2+A*s
  let z := (x*s-b)/m
  have hx : w x < 1 := (w.map_add _ _).trans_lt (max_lt_iff.mpr
    ⟨by rw [map_pow]; exact pow_lt_one₀ zero_le hs (by decide),
      by rw [map_mul,hA,one_mul]; exact hs⟩)
  have hz : w z < 1 := by
    dsimp only [z]
    rw [map_div₀,hm,div_one]
    exact (w.map_sub _ _).trans_lt (max_lt_iff.mpr
      ⟨by rw [map_mul]; exact (mul_le_of_le_one_left' hx.le).trans_lt hs, hb⟩)
  have hxe : x = n*z+c := by
    dsimp [z,x]
    field_simp
    linear_combination he
  refine ⟨z,s,hz,hs,hxe,?_⟩
  rw [← hxe]
  dsimp [z]
  field_simp
  ring

private theorem valuation_quadratic_gauss {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (e f : K) :
    max 1 (max (w (e+f)) (w (e*f))) = max 1 (w e) * max 1 (w f) := by
  wlog h : w e ≤ w f generalizing e f
  · simpa only [add_comm e f, mul_comm e f, mul_comm (max 1 (w e))] using this f e (le_of_not_ge h)
  by_cases hf : w f ≤ 1
  · rw [max_eq_left (h.trans hf),max_eq_left hf,one_mul,max_eq_left]
    exact max_le ((w.map_add _ _).trans (max_le (h.trans hf) hf))
      (by rw [map_mul]; exact mul_le_one₀ (h.trans hf) zero_le hf)
  · have hf' := lt_of_not_ge hf
    rw [max_eq_right hf'.le]
    by_cases he : w e ≤ 1
    · rw [max_eq_left he,one_mul,w.map_add_eq_of_lt_right (he.trans_lt hf'),map_mul,
        max_eq_left (mul_le_of_le_one_left' he),max_eq_right hf'.le]
    · have he' := lt_of_not_ge he
      rw [max_eq_right he'.le,map_mul]
      have hmul : w f ≤ w e * w f := le_mul_of_one_le_left zero_le he'.le
      rw [max_eq_right ((w.map_add _ _).trans ((max_eq_right h).trans_le hmul)),
        max_eq_right (hf'.le.trans hmul)]

private theorem valuation_small_sub_normalize {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {z : K}
    (hz : w z < 1) (e : K) :
    w (z-e) = max 1 (w e) * (if w e < 1 then w (z-e) else 1) := by
  split_ifs with he
  · rw [max_eq_left he.le,one_mul]
  · have he' := le_of_not_gt he
    rw [w.map_sub_eq_of_lt_right (hz.trans_le he'),max_eq_right he',mul_one]

private noncomputable def splitBranch {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A : K}
    (hA : w A = 1) (x : K) : K :=
  if h : w x < 1 then (valuation_exists_small_tangent_root w hA h).choose else 0

private theorem splitBranch_spec {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A : K}
    (hA : w A = 1) {x : K} (hx : w x < 1) :
    w (splitBranch w hA x) < 1 ∧ (splitBranch w hA x)^2+A*splitBranch w hA x = x := by
  simp only [splitBranch,dif_pos hx]
  exact (valuation_exists_small_tangent_root w hA hx).choose_spec

private noncomputable def splitBranchValue {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A : K}
    (hA : w A = 1) (x y : K) : Γ :=
  if w x < 1 then w (y-x*splitBranch w hA x) else 1

open Polynomial in
private noncomputable def splitLinePolynomial {K : Type*} [Field K]
    (A a n m c b : K) : K[X] :=
  let x := C n * X + C c
  let y := C m * X + C b
  y^2+C A*x*y-x^3-C a

open Polynomial in
private theorem splitLinePolynomial_expand {K : Type*} [Field K] (A a n m c b : K) :
    splitLinePolynomial A a n m c b =
      C (-n^3)*X^3 + C (m^2+A*n*m-3*n^2*c)*X^2 +
        C (2*m*b+A*(n*b+c*m)-3*n*c^2)*X + C (b^2+A*c*b-c^3-a) := by
  simp only [splitLinePolynomial, map_neg, map_pow, map_sub, map_add, map_mul, map_ofNat]
  ring

open Polynomial in
private theorem splitLine_factor_expand {K : Type*} [Field K] (q e f : K) :
    C q * X * (X-C e) * (X-C f) =
      C q*X^3 + C (-q*(e+f))*X^2 + C (q*e*f)*X := by
  simp only [map_neg, map_add, map_mul]
  ring

open Polynomial in
private theorem splitLine_branch_product {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    {A a n m c b e f : K} (hA : w A = 1) (ha : w a < 1) (hn : w n ≤ 1) (hm : w m = 1)
    (hc : w c < 1) (hb : w b < 1)
    (hf : splitLinePolynomial A a n m c b = C (-n^3) * X * (X-C e) * (X-C f)) :
    splitBranchValue w hA c b * splitBranchValue w hA (n*e+c) (m*e+b) *
      splitBranchValue w hA (n*f+c) (m*f+b) = w a := by
  let q := -n^3
  have hcoef₂ : m^2+A*n*m-3*n^2*c = -q*(e+f) := by
    have h := congrArg (fun p : K[X] => p.coeff 2) hf
    rw [splitLinePolynomial_expand, splitLine_factor_expand] at h
    norm_num only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, if_true, if_false, q, mul_zero, mul_one,
      add_zero, zero_add, neg_mul] at h ⊢
    exact h
  have hcoef₁ : 2*m*b+A*(n*b+c*m)-3*n*c^2 = q*e*f := by
    have h := congrArg (fun p : K[X] => p.coeff 1) hf
    rw [splitLinePolynomial_expand, splitLine_factor_expand] at h
    norm_num only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, if_true, if_false, q, mul_zero, mul_one,
      add_zero, zero_add, neg_mul] at h ⊢
    exact h
  let O := w.valuationSubring
  let A' : O := ⟨A,hA.le⟩
  let m' : O := ⟨m,hm.le⟩
  let n' : O := ⟨n,hn⟩
  let c' : O := ⟨c,hc.le⟩
  let b' : O := ⟨b,hb.le⟩
  have hq : w q ≤ 1 := by
    dsimp [q]
    rw [Valuation.map_neg,map_pow]
    exact pow_le_one₀ zero_le hn
  have hsum : w (q*(e+f)) ≤ 1 := by
    rw [← show w (-q*(e+f)) = w (q*(e+f)) by rw [neg_mul,Valuation.map_neg],← hcoef₂]
    exact (m'^2+A'*n'*m'-3*n'^2*c').property
  have hprod : w (q*e*f) ≤ 1 := by
    rw [← hcoef₁]
    exact (2*m'*b'+A'*(n'*b'+c'*m')-3*n'*c'^2).property
  have hmax : w q * (max 1 (w e) * max 1 (w f)) = 1 := by
    rw [← valuation_quadratic_gauss w, max_comm 1, ← max_mul_mul_left, ← max_mul_mul_left,
      mul_one, ← map_mul, ← map_mul, ← mul_assoc]
    apply le_antisymm (max_le (max_le hsum hprod) hq)
    rcases lt_or_eq_of_le hn with hn' | hn'
    · have h₁ : w (m^2) = 1 := by rw [map_pow,hm,one_pow]
      have h₂ : w (A*n*m) < 1 := by rw [map_mul,map_mul,hA,hm,one_mul,mul_one]; exact hn'
      have h₃ : w (3*n^2*c) < 1 := by
        rw [map_mul]
        exact (mul_le_of_le_one_left' (3*n'^2).property).trans_lt hc
      have hh : w (m^2+A*n*m-3*n^2*c) = 1 := by
        rw [w.map_sub_eq_of_lt_left _,w.map_add_eq_of_lt_left (h₁ ▸ h₂),h₁]
        rwa [w.map_add_eq_of_lt_left (h₁ ▸ h₂),h₁]
      have hh' : w (q*(e+f)) = 1 := by
        rw [← show w (-q*(e+f)) = w (q*(e+f)) by rw [neg_mul,Valuation.map_neg],← hcoef₂,hh]
      exact hh' ▸ le_trans (le_max_left _ _) (le_max_left _ _)
    · have hh : w q = 1 := by
        dsimp [q]
        rw [Valuation.map_neg,map_pow,hn',one_pow]
      exact hh ▸ le_max_right _ _
  obtain ⟨z,s,hz,hs,hzs,he⟩ := valuation_affine_branch_zero w hA hn hm hc hb
  let F := splitLinePolynomial A a n m c b
  have hF : F.eval z = -a := by
    simp only [F,splitLinePolynomial,eval_add,eval_sub,eval_pow,eval_mul,eval_C,eval_X]
    linear_combination ((m*z+b)+(s+A)*(n*z+c))*he + (n*z+c)^2*hzs
  have hroot (i : K) (hFi : F.eval i = 0) :
      w (z-i) = max 1 (w i) * splitBranchValue w hA (n*i+c) (m*i+b) := by
    have hi : w (n*i+c) < 1 ↔ w i < 1 := by
      refine ⟨fun hi => ?_, fun hi => (w.map_add _ _).trans_lt
        (max_lt_iff.mpr ⟨by rw [map_mul]; exact (mul_le_of_le_one_left' hn).trans_lt hi,hc⟩)⟩
      have he' : (m*i+b)^2+A*(n*i+c)*(m*i+b) = (n*i+c)^3+a := by
        apply sub_eq_zero.mp
        simpa [F,splitLinePolynomial,sub_sub] using hFi
      have hy := valuation_split_y_small w hA ha hi he'
      by_contra! H
      have hmi : w (m*i) = w i := by rw [map_mul,hm,one_mul]
      rw [w.map_add_eq_of_lt_left (hb.trans_le (hmi.symm ▸ H)),hmi] at hy
      exact hy.not_ge H
    rw [valuation_small_sub_normalize w hz i]
    by_cases hi' : w i < 1
    · have hiX := hi.mpr hi'
      simp only [splitBranchValue,if_pos hiX,if_pos hi']
      obtain ⟨hs',he'⟩ := splitBranch_spec w hA hiX
      have hh := valuation_affine_branch_isometry w (b := b) hA hn hm hiX hs' hs he' hzs
      rw [sub_eq_zero.mpr he,sub_zero] at hh
      rw [hh, Valuation.map_sub_swap w z i]
    · simp only [splitBranchValue,if_neg hi',if_neg (fun h => hi' (hi.mp h))]
  have hFe : F.eval e = 0 := by simp [F,hf]
  have hFf : F.eval f = 0 := by simp [F,hf]
  have hF0 : F.eval 0 = 0 := by simp [F,hf]
  have hh := congrArg w hF
  rw [show F = C q * X * (X-C e) * (X-C f) from hf,eval_mul,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,eval_C,
    map_mul,map_mul,map_mul,hroot e hFe,hroot f hFf] at hh
  simp only [Valuation.map_neg] at hh
  have hc' := hroot 0 hF0
  simp only [map_zero,max_eq_left zero_le_one,one_mul,mul_zero,zero_add,sub_zero] at hc'
  rwa [hc',show w q * splitBranchValue w hA c b *
    (max 1 (w e) * splitBranchValue w hA (n*e+c) (m*e+b)) *
    (max 1 (w f) * splitBranchValue w hA (n*f+c) (m*f+b)) =
      (w q * (max 1 (w e) * max 1 (w f))) *
        (splitBranchValue w hA c b * splitBranchValue w hA (n*e+c) (m*e+b) *
          splitBranchValue w hA (n*f+c) (m*f+b)) by ac_rfl,hmax,one_mul] at hh

private theorem splitBranch_neg_product {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    {A a x y : K} (hA : w A = 1) (h : y^2+A*x*y = x^3+a) :
    splitBranchValue w hA x y * splitBranchValue w hA x (-y-A*x) =
      if w x < 1 then w a else 1 := by
  by_cases hx : w x < 1
  · let s := splitBranch w hA x
    have he : -y-A*x-x*s = -(y+x*(A+s)) := by ring
    have hs := (splitBranch_spec w hA hx).2
    simp only [splitBranchValue,if_pos hx]
    change w (y-x*s) * w (-y-A*x-x*s) = w a
    rw [he,Valuation.map_neg,← map_mul,split_factor_mul h hs]
  · simp [splitBranchValue,hx]

private theorem splitBranch_neg_equation {K : Type*} [Field K] {A a x y : K}
    (h : y^2+A*x*y = x^3+a) :
    (-y-A*x)^2+A*x*(-y-A*x) = x^3+a := by
  linear_combination h

open Polynomial in
private theorem splitLine_anchored_product {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    {A a l c b x₁ x₂ : K} (hA : w A = 1) (ha : w a < 1) (hc : w c < 1) (hb : w b < 1)
    (hf : splitLinePolynomial A a 1 l 0 (b-l*c) =
      -((X-C c)*(X-C x₁)*(X-C x₂))) :
    let y (x : K) := l*(x-c)+b
    (splitBranchValue w hA c b * splitBranchValue w hA x₁ (y x₁) *
      splitBranchValue w hA x₂ (y x₂) = w a) ∨
    (splitBranchValue w hA c (-b-A*c) * splitBranchValue w hA x₁ (-y x₁-A*x₁) *
      splitBranchValue w hA x₂ (-y x₂-A*x₂) = w a) := by
  have H (n m e f : K) (hn : w n ≤ 1) (hm : w m ≤ 1) (hor : w m = 1 ∨ w (m+A*n) = 1)
      (hl : m = l*n) (he : x₁ = n*e+c) (hf' : x₂ = n*f+c) :
      (splitBranchValue w hA c b * splitBranchValue w hA x₁ (l*(x₁-c)+b) *
        splitBranchValue w hA x₂ (l*(x₂-c)+b) = w a) ∨
      (splitBranchValue w hA c (-b-A*c) * splitBranchValue w hA x₁ (-(l*(x₁-c)+b)-A*x₁) *
        splitBranchValue w hA x₂ (-(l*(x₂-c)+b)-A*x₂) = w a) := by
    have hcomp : splitLinePolynomial A a n m c b =
        (splitLinePolynomial A a 1 l 0 (b-l*c)).comp (C n*X+C c) := by
      simp [splitLinePolynomial,hl,mul_comp,add_comp,sub_comp,pow_comp,
        C_comp,X_comp,map_sub,map_mul]
      ring
    have hh : splitLinePolynomial A a n m c b = C (-n^3)*X*(X-C e)*(X-C f) := by
      rw [hcomp,hf]
      simp [neg_comp,mul_comp,sub_comp,C_comp,X_comp,he,hf',map_neg,map_pow,map_add,map_mul]
      ring
    have hye : l*(x₁-c)+b = m*e+b := by rw [he,hl]; ring
    have hyf : l*(x₂-c)+b = m*f+b := by rw [hf',hl]; ring
    rcases hor with hm' | hm'
    · left
      rw [hye,hyf,he,hf']
      exact splitLine_branch_product w hA ha hn hm' hc hb hh
    · right
      let m' := -(m+A*n)
      let b' := -b-A*c
      have hm'' : w m' = 1 := by dsimp only [m']; rwa [Valuation.map_neg]
      have hb' : w b' < 1 := (w.map_sub _ _).trans_lt (max_lt_iff.mpr
        ⟨by simpa using hb,by rw [map_mul,hA,one_mul]; exact hc⟩)
      have hh' : splitLinePolynomial A a n m' c b' = splitLinePolynomial A a n m c b := by
        simp [splitLinePolynomial,m',b',map_neg,map_add,map_sub,map_mul]
        ring
      rw [hye,hyf,he,hf']
      have he' : -(m*e+b)-A*(n*e+c) = m'*e+b' := by dsimp [m',b']; ring
      have hf'' : -(m*f+b)-A*(n*f+c) = m'*f+b' := by dsimp [m',b']; ring
      rw [he',hf'']
      exact splitLine_branch_product w hA ha hn hm'' hc hb' (hh'.trans hh)
  by_cases hl : w l ≤ 1
  · have hor : w l = 1 ∨ w (l+A*1) = 1 := by
      by_cases h : w l = 1
      · exact Or.inl h
      · right
        rw [mul_one,w.map_add_eq_of_lt_right (hA.symm ▸ lt_of_le_of_ne hl h),hA]
    exact H 1 l (x₁-c) (x₂-c) (by simp) hl hor (by ring)
      (by ring : x₁ = 1*(x₁-c)+c) (by ring : x₂ = 1*(x₂-c)+c)
  · have hl' := lt_of_not_ge hl
    have hn : w l⁻¹ ≤ 1 := by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ hl').le
    have hl₀ : l ≠ 0 := fun h => by simp [h] at hl'
    exact H l⁻¹ 1 (l*(x₁-c)) (l*(x₂-c)) hn (by simp) (Or.inl (by simp)) (mul_inv_cancel₀ hl₀).symm
      (by field_simp; ring : x₁ = l⁻¹*(l*(x₁-c))+c)
      (by field_simp; ring : x₂ = l⁻¹*(l*(x₂-c))+c)

private noncomputable def splitPointWeight {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A a : K} (hA : w A = 1) :
    (splitNodalCurve A a).toAffine.Point → Γ
  | .zero => 1
  | .some x y _ => splitBranchValue w hA x y

private theorem split_branch_pair_degree {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    {A a x y : K} (hA : w A = 1) (h : y^2+A*x*y = x^3+a) :
    ∃ n : ℕ, splitBranchValue w hA x y * splitBranchValue w hA x (-y-A*x) = (w a)^n := by
  rw [splitBranch_neg_product w hA h]
  split
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

open Polynomial WeierstrassCurve in
private theorem split_chord_degree {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    {A a : K} (hA : w A = 1) (ha : w a < 1) (ha0 : a ≠ 0)
    (P Q : (splitNodalCurve A a).toAffine.Point) :
    ∃ m n : ℕ, splitPointWeight w hA P * splitPointWeight w hA Q * (w a)^m =
      splitPointWeight w hA (P+Q) * (w a)^n := by
  classical
  let W := (splitNodalCurve A a).toAffine
  let θ := splitBranchValue w hA
  have ha' : w a ≠ 0 := map_ne_zero w |>.mpr ha0
  cases P with
  | zero => exact ⟨0,0,by rw [← Affine.Point.zero_def, zero_add]; simp [splitPointWeight]⟩
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact ⟨0,0,by rw [← Affine.Point.zero_def, add_zero]; simp [splitPointWeight]⟩
    | some x₂ y₂ h₂ =>
      have he1 := splitNodalEquation.mp h₁.1
      have he2 := splitNodalEquation.mp h₂.1
      by_cases hv : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [Affine.Point.add_of_Y_eq hv.1 hv.2]
        obtain ⟨n, hn⟩ := split_branch_pair_degree w hA he2
        refine ⟨0,n,?_⟩
        change θ x₁ y₁ * θ x₂ y₂ * (w a)^0 = 1 * (w a)^n
        rw [hv.1,hv.2,pow_zero,mul_one,one_mul,mul_comm]
        simpa [W,Affine.negY,splitNodalCurve,θ] using hn
      · rw [Affine.Point.add_some hv]
        let l := W.slope x₁ x₂ y₁ y₂
        let x₃ := W.addX x₁ x₂ l
        let y (x : K) := l*(x-x₁)+y₁
        have hy₁ : y x₁ = y₁ := by simp [y]
        have hy₂ : y x₂ = y₂ := by
          by_cases hx : x₁ = x₂
          · rw [← hx,hy₁]
            exact Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx (fun hy => hv ⟨hx,hy⟩)
          · dsimp only [y,l]
            rw [Affine.slope_of_X_ne hx]
            field_simp [sub_ne_zero.mpr hx]
            <;> ring
        have hfac : splitLinePolynomial A a 1 l 0 (y₁-l*x₁) =
            -((X-C x₁)*(X-C x₂)*(X-C x₃)) := by
          convert Affine.addPolynomial_slope h₁.1 h₂.1 hv using 1
          change splitLinePolynomial A a 1 l 0 (y₁-l*x₁) = W.addPolynomial x₁ y₁ l
          simp [splitLinePolynomial,Affine.addPolynomial,Affine.linePolynomial,
            Affine.polynomial, W, splitNodalCurve, map_sub, map_mul]
          ring
        have hyc (c : K) : y c-l*c = y₁-l*x₁ := by dsimp [y]; ring
        have hY (z c : K) : l*(z-c)+y c = y z := by dsimp [y]; ring
        have he3 : (y x₃)^2+A*x₃*y x₃ = x₃^3+a := by
          have hroot : (splitLinePolynomial A a 1 l 0 (y₁-l*x₁)).eval x₃ = 0 := by
            rw [hfac]; simp
          apply sub_eq_zero.mp
          simpa [splitLinePolynomial,y,sub_sub, show l*x₃+(y₁-l*x₁) = l*(x₃-x₁)+y₁ by ring] using hroot
        let ζ (x : K) := -y x-A*x
        have hor (c e f : K) (hc : w c < 1)
            (hEq : (y c)^2+A*c*y c = c^3+a)
            (hf : (X-C c)*(X-C e)*(X-C f) = (X-C x₁)*(X-C x₂)*(X-C x₃)) :
            (θ c (y c)*θ e (y e)*θ f (y f) = w a) ∨
              (θ c (ζ c)*θ e (ζ e)*θ f (ζ f) = w a) := by
          have hb := valuation_split_y_small w hA ha hc hEq
          have hpol : splitLinePolynomial A a 1 l 0 (y c-l*c) =
              -((X-C c)*(X-C e)*(X-C f)) := by rw [hyc,hfac,hf]
          simpa only [θ,ζ,hY] using splitLine_anchored_product w hA ha hc hb hpol
        have hplus : W.addY x₁ x₂ y₁ l = ζ x₃ := by
          simp [Affine.addY,Affine.negY,Affine.negAddY,W,splitNodalCurve,ζ,y,x₃]
        change (∃ m n : ℕ, θ x₁ y₁ * θ x₂ y₂ * (w a)^m =
          θ x₃ (W.addY x₁ x₂ y₁ l) * (w a)^n)
        rw [hplus]
        change ∃ m n : ℕ, θ x₁ y₁ * θ x₂ y₂ * (w a)^m = θ x₃ (ζ x₃) * (w a)^n
        rw [← hy₁,← hy₂]
        have he1' : (y x₁)^2+A*x₁*y x₁ = x₁^3+a := hy₁ ▸ he1
        have he2' : (y x₂)^2+A*x₂*y x₂ = x₂^3+a := hy₂ ▸ he2
        obtain ⟨i, hi⟩ := split_branch_pair_degree w hA he1'
        obtain ⟨j, hj⟩ := split_branch_pair_degree w hA he2'
        obtain ⟨k, hk⟩ := split_branch_pair_degree w hA he3
        change θ x₁ (y x₁) * θ x₁ (ζ x₁) = (w a)^i at hi
        change θ x₂ (y x₂) * θ x₂ (ζ x₂) = (w a)^j at hj
        change θ x₃ (y x₃) * θ x₃ (ζ x₃) = (w a)^k at hk
        have H :
            (∃ n : ℕ, θ x₁ (y x₁)*θ x₂ (y x₂)*θ x₃ (y x₃) = (w a)^n) ∨
              θ x₁ (ζ x₁)*θ x₂ (ζ x₂)*θ x₃ (ζ x₃) = w a := by
          by_cases h₁' : w x₁ < 1
          · rcases hor x₁ x₂ x₃ h₁' he1' rfl with h | h
            · exact Or.inl ⟨1, by simpa using h⟩
            · exact Or.inr h
          by_cases h₂' : w x₂ < 1
          · rcases hor x₂ x₁ x₃ h₂' he2' (by ac_rfl) with h | h
            · exact Or.inl ⟨1, by simpa [mul_comm (θ x₂ (y x₂)) (θ x₁ (y x₁))] using h⟩
            · exact Or.inr (by simpa [mul_comm (θ x₂ (ζ x₂)) (θ x₁ (ζ x₁))] using h)
          by_cases h₃' : w x₃ < 1
          · rcases hor x₃ x₁ x₂ h₃' he3 (by ac_rfl) with h | h
            · exact Or.inl ⟨1, by simpa only [pow_one, mul_assoc, mul_left_comm, mul_comm] using h⟩
            · exact Or.inr (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h)
          exact Or.inl ⟨0, by simp [θ,splitBranchValue,h₁',h₂',h₃']⟩
        have h₃₀ : θ x₃ (y x₃) ≠ 0 := by
          intro hh
          exact pow_ne_zero k ha' (by simpa [hh] using hk.symm)
        rcases H with ⟨n,hn⟩ | hn
        · refine ⟨k,n,?_⟩
          rw [← hk,← hn]
          ac_rfl
        · refine ⟨k+1,i+j+k,?_⟩
          apply mul_right_cancel₀ h₃₀
          rw [pow_succ,pow_add,pow_add,← hi,← hj,← hk,← hn]
          ac_rfl

open WeierstrassCurve Polynomial in
private theorem split_from_centered_model {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (W : WeierstrassCurve K) (hI : W.IsIntegral w.valuationSubring)
    (h₂ : w W.b₂ = 1) (h₃ : w W.a₃ < 1) (h₄ : w W.a₄ < 1) (h₆ : W.a₆ = 0) :
    ∃ r s t A a : K, w r < 1 ∧ w s ≤ 1 ∧ w t < 1 ∧ w A = 1 ∧ w a < 1 ∧
      unitChange 0 s 0 • (unitChange r 0 t • W) = splitNodalCurve A a := by
  let V := w.valuationSubring
  have h1 : w W.a₁ ≤ 1 := by obtain ⟨X,rfl⟩ := hI.integral; exact X.a₁.property
  have h2 : w W.a₂ ≤ 1 := by obtain ⟨X,rfl⟩ := hI.integral; exact X.a₂.property
  have hn2 : w (2 : K) ≤ 1 := (2 : V).property
  have hn3 : w (3 : K) ≤ 1 := (3 : V).property
  have hn6 : w (6 : K) ≤ 1 := (6 : V).property
  have hn12 : w (12 : K) ≤ 1 := (12 : V).property
  have hconst : w (W.a₁*W.a₃+2*W.a₄) < 1 := (w.map_add _ _).trans_lt
    (max_lt_iff.mpr ⟨by rw [map_mul]; exact (mul_le_of_le_one_left' h1).trans_lt h₃,
      by rw [map_mul]; exact (mul_le_of_le_one_left' hn2).trans_lt h₄⟩)
  obtain ⟨r,hr,he⟩ := valuation_exists_small_cubic_root w (a := 0) (b := 6)
    (c := W.b₂) (d := W.a₁*W.a₃+2*W.a₄) (by simp) hn6 h₂ hconst
  simp only [zero_mul,zero_add,b₂] at he
  have hc₃ : w (W.a₃+W.a₁*r) < 1 := (w.map_add _ _).trans_lt
    (max_lt_iff.mpr ⟨h₃,by rw [map_mul]; exact (mul_le_of_le_one_left' h1).trans_lt hr⟩)
  have hc₄ : w (W.a₄+2*W.a₂*r+3*r^2) < 1 := (w.map_add _ _).trans_lt
    (max_lt_iff.mpr ⟨(w.map_add _ _).trans_lt (max_lt_iff.mpr
      ⟨h₄,by rw [map_mul,map_mul]; exact (mul_le_of_le_one_left'
        (mul_le_one₀ hn2 zero_le h2)).trans_lt hr⟩),
      by rw [map_mul,map_pow]; exact (mul_le_of_le_one_left' hn3).trans_lt (pow_lt_one₀ zero_le hr (by decide))⟩)
  have htu : ∃ t : K, w t < 1 ∧ W.a₃+W.a₁*r+2*t = 0 ∧
      W.a₄+2*W.a₂*r+3*r^2-W.a₁*t = 0 := by
    by_cases H : w (2 : K) = 1
    · have H₀ : (2 : K) ≠ 0 := fun h => by simp [h] at H
      let t := -(W.a₃+W.a₁*r)/2
      have ht : w t < 1 := by dsimp only [t]; rwa [map_div₀,H,div_one,Valuation.map_neg]
      refine ⟨t,ht,?_,?_⟩
      · dsimp [t]; field_simp; ring
      · dsimp [t]; field_simp; linear_combination he
    · have H' : w W.a₁ = 1 := by
        by_contra H'
        have ha : w W.a₁ < 1 := lt_of_le_of_ne h1 H'
        have hb : w (4 * W.a₂) < 1 := by
          rw [show (4 : K) = 2^2 by ring,map_mul,map_pow]
          exact (mul_le_of_le_one_right' h2).trans_lt
            (pow_lt_one₀ zero_le (lt_of_le_of_ne hn2 H) (by decide))
        exact ((w.map_add (W.a₁^2) (4*W.a₂)).trans_lt
          (max_lt_iff.mpr ⟨by rw [map_pow]; exact pow_lt_one₀ zero_le ha (by decide),hb⟩)).ne h₂
      have H₀ : W.a₁ ≠ 0 := fun h => by simp [h] at H'
      let t := (W.a₄+2*W.a₂*r+3*r^2)/W.a₁
      have ht : w t < 1 := by dsimp only [t]; rwa [map_div₀,H',div_one]
      refine ⟨t,ht,?_,?_⟩
      · dsimp [t]; field_simp; linear_combination he
      · dsimp [t]; field_simp; ring
  obtain ⟨t,ht,he₃,he₄⟩ := htu
  let Z := unitChange r 0 t • W
  have hZI : Z.IsIntegral V := integral_unitChange w hI hr.le (by simp) ht.le
  have hZ₃ : Z.a₃ = 0 := by simpa [Z,unitChange,variableChange_a₃,mul_comm,add_comm,add_left_comm] using he₃
  have hZ₄ : Z.a₄ = 0 := by
    simp only [Z,unitChange,variableChange_a₄,inv_one,Units.val_one,one_pow,one_mul,
      zero_mul,mul_zero,sub_zero,add_zero,zero_add]
    linear_combination he₄
  have hZb_eq : Z.b₂ = W.b₂ + 12*r := by
    simp [Z,unitChange,variableChange_a₁,variableChange_a₂,b₂]
    ring
  have hZ₂ : w Z.b₂ = 1 := by
    rw [hZb_eq, w.map_add_eq_of_lt_left _, h₂]
    rw [h₂,map_mul]
    exact (mul_le_of_le_one_left' hn12).trans_lt hr
  have hZ₆ : w Z.a₆ < 1 := by
    let q : V := ⟨W.a₄,h₄.le⟩
    let p : V := ⟨W.a₃,h₃.le⟩
    let a1 : V := ⟨W.a₁,h1⟩
    let a2 : V := ⟨W.a₂,h2⟩
    let r' : V := ⟨r,hr.le⟩
    let t' : V := ⟨t,ht.le⟩
    let I := IsLocalRing.maximalIdeal V
    have hr' : r' ∈ I := w.mem_maximalIdeal_iff.mpr hr
    have ht' : t' ∈ I := w.mem_maximalIdeal_iff.mpr ht
    have hh : r' * (q+r'*a2+r'^2) - t'*(p+r'*a1+t') ∈ I :=
      I.sub_mem (I.mul_mem_right _ hr') (I.mul_mem_right _ ht')
    have hh' := w.mem_maximalIdeal_iff.mp hh
    change w (r*(W.a₄+r*W.a₂+r^2)-t*(W.a₃+r*W.a₁+t)) < 1 at hh'
    convert hh' using 2
    simp [Z,unitChange,variableChange_a₆,h₆]
    ring
  have hZa₁ : w Z.a₁ ≤ 1 := by obtain ⟨U,hU⟩ := hZI.integral; rw [hU]; exact U.a₁.property
  have hZa₂ : w Z.a₂ ≤ 1 := by obtain ⟨U,hU⟩ := hZI.integral; rw [hU]; exact U.a₂.property
  let p : K[X] := Polynomial.X^2 + Polynomial.C Z.a₁ * Polynomial.X - Polynomial.C Z.a₂
  have hp : p.degree = 2 := by
    dsimp [p]
    compute_degree <;> first | decide | norm_num [WithBot.unbotD]
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root p (by simp [hp])
  have he' : s^2+Z.a₁*s = Z.a₂ := by
    have he : p.eval s = 0 := hs
    exact sub_eq_zero.mp (by simpa [p] using he)
  have hs' : w s ≤ 1 := by
    by_contra! H
    have hev : w (Z.a₁*s) < w (s^2) := by
      rw [map_mul,map_pow,pow_two]
      exact (mul_le_of_le_one_left' hZa₁).trans_lt
        (lt_mul_of_one_lt_left (zero_lt_one.trans H) H)
    have hh := congrArg w he'
    rw [w.map_add_eq_of_lt_left hev,map_pow] at hh
    exact H.not_ge ((le_self_pow₀ H.le (by decide : 2 ≠ 0)).trans (hh ▸ hZa₂))
  let A := Z.a₁+2*s
  have hA : w A = 1 := by
    have heq : A^2 = Z.b₂ := by simp only [A,b₂]; linear_combination 4*he'
    have hh := congrArg w heq
    rw [map_pow,hZ₂] at hh
    rcases lt_trichotomy (w A) 1 with h | h | h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : (2 : ℕ) ≠ 0)).ne hh)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : (2 : ℕ) ≠ 0)).ne hh.symm)
  refine ⟨r,s,t,A,Z.a₆,hr,hs',ht,hA,hZ₆,?_⟩
  change unitChange 0 s 0 • Z = splitNodalCurve A Z.a₆
  ext
  · simp [A, splitNodalCurve, unitChange, variableChange_a₁]
  · simp only [splitNodalCurve, unitChange, variableChange_a₂, inv_one, Units.val_one,
      one_pow, one_mul, mul_zero, zero_mul, add_zero]
    linear_combination -he'
  · simp [splitNodalCurve, unitChange, variableChange_a₃, hZ₃]
  · simp [splitNodalCurve, unitChange, variableChange_a₄, hZ₃, hZ₄]
  · simp [splitNodalCurve, unitChange, variableChange_a₆]

private theorem split_discriminant_valuation {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A a : K}
    (hA : w A = 1) (ha : w a < 1) :
    w (splitNodalCurve A a).Δ = w a := by
  have he : (splitNodalCurve A a).Δ = -(A^6+432*a)*a := by
    simp [splitNodalCurve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have h432 : w (432 : K) ≤ 1 := (432 : w.valuationSubring).property
  have hu : w (A^6) = 1 := by rw [map_pow,hA,one_pow]
  have hsmall : w (432*a) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_left' h432).trans_lt ha
  rw [he,map_mul,Valuation.map_neg,w.map_add_eq_of_lt_left (hu ▸ hsmall),hu,one_mul]

private theorem circle_hom_of_component_indices {G Γ : Type*} [AddGroup G]
    [LinearOrderedCommGroupWithZero Γ] {q : Γ} (hq : q ≠ 0)
    (hinj : Function.Injective (fun j : ℤ => q^j)) {d : ℕ} (hd : 0 < d)
    (θ : G → Γ) (i : G → ℤ) (f : G → ℝ)
    (hθ : ∀ P, θ P = q^(i P)) (hzero : θ 0 = 1)
    (hadd : ∀ P Q, ∃ m n : ℕ, θ P*θ Q*(q^d)^m = θ (P+Q)*(q^d)^n)
    (hir : ∀ P, 0 ≤ i P ∧ i P < d)
    (hf : ∀ P, f P = min (i P : ℝ) ((d : ℝ) - i P)) :
    ∃ t : G →+ UnitAddCircle, (∀ P, d • t P = 0) ∧
      ∀ P, ∃ a : ℝ, a ∈ Set.Ico 0 1 ∧ t P = (a : UnitAddCircle) ∧
        f P = min (a*(d : ℝ)) ((1-a)*(d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let a (P : G) : ℝ := (i P : ℝ)/d
  let t : G →+ UnitAddCircle := {
    toFun := fun P => (a P : UnitAddCircle)
    map_zero' := by
      have H : i 0 = 0 := hinj (by simpa only [zpow_zero, ← hθ] using hzero)
      simp [a,H]
    map_add' := by
      intro P Q
      obtain ⟨m,n,hm⟩ := hadd P Q
      have hp (s : ℕ) : (q^d)^s = q^((d : ℤ)*(s : ℤ)) := by
        simpa only [zpow_natCast] using (zpow_mul q (d : ℤ) (s : ℤ)).symm
      simp only [hθ, hp, ← zpow_add₀ hq] at hm
      have he := hinj hm
      have hcast : (i P : ℝ) + i Q + d*(m : ℝ) = i (P+Q) + d*(n : ℝ) := by
        exact_mod_cast he
      have hR : a (P+Q) - (a P+a Q) = ((m : ℤ) - n : ℤ) := by
        dsimp [a]
        push_cast
        field_simp
        linarith
      rw [← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨(m : ℤ)-n, by simpa [zsmul_eq_mul] using hR.symm⟩
  }
  refine ⟨t,?_,?_⟩
  · intro P
    change d • (a P : UnitAddCircle) = 0
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨i P,?_⟩
    simp only [UnitAddCircle, zsmul_eq_mul, mul_one, nsmul_eq_mul]
    dsimp [a]
    field_simp
  · intro P
    have hlo : (0 : ℝ) ≤ i P := by exact_mod_cast (hir P).1
    have hhi : (i P : ℝ) < d := by exact_mod_cast (hir P).2
    refine ⟨a P,⟨div_nonneg hlo hd'.le, (div_lt_one hd').2 hhi⟩,rfl,?_⟩
    rw [hf]
    have h : a P * (d : ℝ) = i P := div_mul_cancel₀ _ hd'.ne'
    rw [sub_mul,one_mul,h]

open WeierstrassCurve in
private noncomputable def pointCurveTransport {K : Type*} [Field K] {W W' : WeierstrassCurve K}
    (h : W = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst W'
  exact AddMonoidHom.id _

open WeierstrassCurve in
private theorem pointCurveTransport_some {K : Type*} [Field K] {W W' : WeierstrassCurve K}
    (e : W = W') {x y : K} (h : W.toAffine.Nonsingular x y) :
    ∃ h' : W'.toAffine.Nonsingular x y, pointCurveTransport e (.some x y h) = .some _ _ h' := by
  subst W'
  exact ⟨h,rfl⟩

open WeierstrassCurve in
private noncomputable def pointFieldExtension {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) : W.toAffine.Point →+ (W.map (algebraMap K L)).toAffine.Point := by
  have e : W = W.toAffine.baseChange K := (W.map_id).symm
  exact (Affine.Point.baseChange (W' := W.toAffine) K L).comp (pointCurveTransport e)

open WeierstrassCurve in
private theorem pointFieldExtension_some {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) {x y : K} (h : W.toAffine.Nonsingular x y) :
    ∃ h' : (W.map (algebraMap K L)).toAffine.Nonsingular (algebraMap K L x) (algebraMap K L y),
      pointFieldExtension W (.some x y h) = .some _ _ h' := by
  let e : W = W.toAffine.baseChange K := (W.map_id).symm
  let g := Affine.Point.baseChange (W' := W.toAffine) K L
  obtain ⟨_, hh⟩ := pointCurveTransport_some e h
  have h' : (W.map (algebraMap K L)).toAffine.Nonsingular (algebraMap K L x) (algebraMap K L y) :=
    (W.toAffine.map_nonsingular (algebraMap K L).injective x y).2 h
  exact ⟨h', (congrArg g hh).trans rfl⟩

open WeierstrassCurve in
private theorem pointGradientSize_extension {K L D Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero D] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K D) (w : Valuation L Γ) (he : v.IsEquiv (w.comap (algebraMap K L)))
    (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    ∃ x : K, v x = pointGradientSize v W P ∧
      w (algebraMap K L x) = pointGradientSize w (W.map (algebraMap K L)) (pointFieldExtension W P) := by
  cases P with
  | zero =>
    refine ⟨1,by simp [pointGradientSize],?_⟩
    change w (algebraMap K L 1) = pointGradientSize w _ (pointFieldExtension W 0)
    simp only [map_one,map_zero]
    rfl
  | some x y h =>
    obtain ⟨h',hh⟩ := pointFieldExtension_some (L := L) W h
    rw [hh]
    have hx : 1 < v x ↔ 1 < w (algebraMap K L x) := by
      simpa using he.lt_iff_lt (x := 1) (y := x)
    by_cases H : 1 < v x
    · exact ⟨1, by simp [pointGradientSize,H], by simp [pointGradientSize,hx.mp H]⟩
    simp only [pointGradientSize, if_neg H, if_neg (fun h => H (hx.mpr h))]
    let n := tangentNumerator W x y
    let d := tangentDenominator W x y
    have hen : tangentNumerator (W.map (algebraMap K L)) (algebraMap K L x) (algebraMap K L y) =
        algebraMap K L n := by exact (map_tangentNumerator (algebraMap K L) W x y).symm
    have hed : tangentDenominator (W.map (algebraMap K L)) (algebraMap K L x) (algebraMap K L y) =
        algebraMap K L d := by exact (map_tangentDenominator (algebraMap K L) W x y).symm
    rw [hen,hed]
    rcases le_total (v n) (v d) with H | H
    · exact ⟨d,(max_eq_right H).symm,(max_eq_right (he.le_iff_le.mp H)).symm⟩
    · exact ⟨n,(max_eq_left H).symm,(max_eq_left (he.le_iff_le.mp H)).symm⟩

private theorem valuation_lift_uniformizer_power {K L Γ : Type*} [Field K] [Field L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K (WithZero (Multiplicative ℤ)))
    (w : Valuation L Γ) (f : K →+* L) (he : v.IsEquiv (w.comap f))
    {π x : K} (hπ : v π = WithZero.exp (-1)) (hx : x ≠ 0) :
    w (f x) = w (f π) ^ (-WithZero.log (v x)) := by
  rw [← map_zpow₀, ← map_zpow₀]
  apply he.eq_iff.mp
  rw [map_zpow₀,hπ]
  have hn : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) ^
      (-WithZero.log (v x)) ≠ 0 := zpow_ne_zero _ (by simp)
  calc
    v x = WithZero.exp (WithZero.log (v x)) := (WithZero.exp_log ((map_ne_zero v).2 hx)).symm
    _ = WithZero.exp (WithZero.log (WithZero.exp (-1 : ℤ) ^ (-WithZero.log (v x)))) := by
      congr 1
      simp
    _ = _ := WithZero.exp_log hn

private theorem component_index_of_two_factors {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] {q U V : Γ} {r d : ℤ}
    (hq : 0 < q) (hq' : q < 1) (hU : U < 1) (hV : V < 1)
    (hmax : max U V = q^r) (hprod : U*V = q^d) :
    ∃ i : ℤ, (0 ≤ i ∧ i < d) ∧ U = q^i ∧ r = min i (d-i) := by
  have hr : 0 < r := (zpow_lt_one_iff_right_of_lt_one₀ hq hq').mp
    (hmax ▸ max_lt_iff.mpr ⟨hU,hV⟩)
  have H {u v : Γ} (h : u = q^r) (hp : u*v = q^d) : v = q^(d-r) := by
    apply mul_left_cancel₀ (zpow_ne_zero r hq.ne')
    rw [← zpow_add₀ hq.ne', ← h, hp, show r+(d-r) = d by omega]
  rcases le_total U V with h | h
  · have hv : V = q^r := (max_eq_right h).symm.trans hmax
    have hu := H hv ((mul_comm V U).trans hprod)
    have hr' : 0 < d-r := (zpow_lt_one_iff_right_of_lt_one₀ hq hq').mp (hu ▸ hU)
    have hle : r ≤ d-r := (zpow_le_zpow_iff_right_of_lt_one₀ hq hq').mp (hu ▸ hv ▸ h)
    refine ⟨d-r,⟨hr'.le,by omega⟩, hu,?_⟩
    rw [show d-(d-r) = r by omega,min_eq_right hle]
  · have hu : U = q^r := (max_eq_left h).symm.trans hmax
    have hv := H hu hprod
    have hr' : 0 < d-r := (zpow_lt_one_iff_right_of_lt_one₀ hq hq').mp (hv ▸ hV)
    have hle : r ≤ d-r := (zpow_le_zpow_iff_right_of_lt_one₀ hq hq').mp (hu ▸ hv ▸ h)
    exact ⟨r,⟨hr.le,by omega⟩,hu,(min_eq_left hle).symm⟩

private theorem pointGradientSize_transport {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {X Y : WeierstrassCurve K}
    (e : X = Y) (P : X.toAffine.Point) :
    pointGradientSize w Y (pointCurveTransport e P) = pointGradientSize w X P := by
  subst Y
  rfl

private theorem integral_map_of_valuation_equiv {K L D Γ : Type*} [Field K] [Field L]
    [LinearOrderedCommGroupWithZero D] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K D) (w : Valuation L Γ) (f : K →+* L)
    (he : v.IsEquiv (w.comap f)) (W : WeierstrassCurve K) (hI : W.IsIntegral v.valuationSubring) :
    (W.map f).IsIntegral w.valuationSubring := by
  obtain ⟨U, rfl⟩ := hI.integral
  let lift (x : v.valuationSubring) : w.valuationSubring := by
    have hx : v (x : K) ≤ 1 := x.property
    refine ⟨f x,?_⟩
    change w (f x) ≤ 1
    simpa only [Valuation.comap_apply, map_one] using
      (he.le_iff_le (x := (x : K)) (y := 1)).mp (by simpa only [map_one] using hx)
  exact WeierstrassCurve.isIntegral_of_exists_lift _
    ⟨lift U.a₁, rfl⟩ ⟨lift U.a₂, rfl⟩ ⟨lift U.a₃, rfl⟩ ⟨lift U.a₄, rfl⟩ ⟨lift U.a₆, rfl⟩

private theorem exists_centered_model_of_gradient {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (W : WeierstrassCurve K) (hI : W.IsIntegral w.valuationSubring)
    (h : ∃ Q : W.toAffine.Point, pointGradientSize w W Q ≠ 1) :
    ∃ x y : K, w x ≤ 1 ∧
      let Z := unitChange x 0 y • W
      Z.IsIntegral w.valuationSubring ∧ w Z.a₃ < 1 ∧ w Z.a₄ < 1 ∧ Z.a₆ = 0 := by
  obtain ⟨U, rfl⟩ := hI.integral
  obtain ⟨Q, hQ⟩ := h
  have hn : ¬ smoothReductionAt w U Q :=
    fun hs => hQ ((pointGradientSize_eq_one_iff w U Q).2 hs)
  cases Q with
  | zero => exact (hn trivial).elim
  | some x y h =>
    exact ⟨x,y,le_of_not_gt (fun hx => hn (Or.inl hx)),centered_change w U h hn⟩

open WeierstrassCurve in
private theorem split_point_index {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {A a : K}
    (hA : w A = 1) (ha : w a < 1) {q : Γ} (hq : 0 < q) (hq' : q < 1)
    {d : ℕ} (hd : 0 < d) (ha' : w a = q^d) (P : (splitNodalCurve A a).toAffine.Point)
    {r : ℤ} (hr : pointGradientSize w (splitNodalCurve A a) P = q^r) :
    ∃ i : ℤ, (0 ≤ i ∧ i < d) ∧ splitPointWeight w hA P = q^i ∧ r = min i ((d : ℤ)-i) := by
  have hinj := zpow_right_injective₀ hq hq'.ne
  have hreg (hg : pointGradientSize w (splitNodalCurve A a) P = 1)
      (hw : splitPointWeight w hA P = 1) :
      ∃ i : ℤ, (0 ≤ i ∧ i < d) ∧ splitPointWeight w hA P = q^i ∧ r = min i ((d : ℤ)-i) := by
    have hr₀ : r = 0 := hinj (by simpa only [hg, zpow_zero] using hr.symm)
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    exact ⟨0, ⟨le_rfl,hd'⟩, by simpa only [zpow_zero] using hw,
      by simp [hr₀]⟩
  cases P with
  | zero => exact hreg rfl rfl
  | some x y h =>
    have he := splitNodalEquation.mp h.1
    have hg (hx : w x ≤ 1) :
        pointGradientSize w (splitNodalCurve A a) (.some x y h) =
          max (w (3*x^2-A*y)) (w (2*y+A*x)) := by
      simp [pointGradientSize, not_lt.mpr hx, tangentNumerator, tangentDenominator, splitNodalCurve]
    by_cases hx : w x < 1
    · let z := splitBranch w hA x
      obtain ⟨hz,he'⟩ := splitBranch_spec w hA hx
      have hyv := valuation_split_y_small w hA ha hx he
      have hmax : max (w (y-x*z)) (w (y+x*(A+z))) = q^r := by
        rw [valuation_split_factor_max w hA hz, ← valuation_split_tangent_max w hA hx, ← hg hx.le, hr]
      have hlt : max (w (y-x*z)) (w (y+x*(A+z))) < 1 := by
        rw [valuation_split_factor_max w hA hz]
        exact max_lt_iff.mpr ⟨hx,hyv⟩
      have hprod : w (y-x*z) * w (y+x*(A+z)) = q^(d : ℤ) := by
        rw [← map_mul, split_factor_mul he he', ha', zpow_natCast]
      simpa only [splitPointWeight,splitBranchValue,if_pos hx,z] using
        component_index_of_two_factors hq hq' (max_lt_iff.mp hlt).1 (max_lt_iff.mp hlt).2 hmax hprod
    · apply hreg _ (by simp [splitPointWeight,splitBranchValue,hx])
      rcases eq_or_lt_of_le (le_of_not_gt hx) with hxu | hxp
      · let V : WeierstrassCurve w.valuationSubring :=
          splitNodalCurve ⟨A,hA.le⟩ ⟨a,ha.le⟩
        have hy := valuation_y_le_one w V hxu.ge h.1
        exact (hg hxu.ge).trans (valuation_split_tangent_unit w hA ha hxu.symm hy he)
      · simp [pointGradientSize,hxp]

private theorem multiplicativeComponent {k : Type u} [Field k] [Finite k]
    (v : Place k) (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (C : WeierstrassCurve.VariableChange (RatFunc k)) (hC : minimalModel v E = C • E)
    (hm : multiplicativePlace v E) :
    ∃ t : E.toAffine.Point →+ UnitAddCircle,
      (∀ Q : E.toAffine.Point, discOrder v E • t Q = 0) ∧
      ∀ Q : E.toAffine.Point, ∃ a : ℝ, a ∈ Set.Ico 0 1 ∧ t Q = (a : UnitAddCircle) ∧
        foldedGradient v (C • E) (changePointHom E C Q) =
          min (a * (discOrder v E : ℝ)) ((1 - a) * (discOrder v E : ℝ)) := by
  classical
  let W := C • E
  let b := placeValuation v
  have hI : W.IsIntegral b.valuationSubring :=
    (integralAt_iff v W).1 (show integralAt v (C • E) from hC ▸ (minimalModel_spec v E).2.1)
  have hc : b W.c₄ = 1 := by dsimp [W,b]; rw [← hC]; exact hm.2
  by_cases hsing : ∃ Q : W.toAffine.Point, pointGradientSize b W Q ≠ 1
  swap
  · push Not at hsing
    refine ⟨0, by simp, fun Q => ⟨0,by simp,by norm_cast,?_⟩⟩
    have hh := hsing (changePointHom E C Q)
    change pointGradientSize (placeValuation v) (C • E) (changePointHom E C Q) = 1 at hh
    simp [foldedGradient, hh]
  -- Center at a point whose reduction is singular.
  obtain ⟨x,y,hx,hZI,hZ₃,hZ₄,hZ₆⟩ := exists_centered_model_of_gradient b W hI hsing
  let D := unitChange x 0 y
  let Z := D • W
  have hZb : b Z.b₂ = 1 :=
    centered_b2_unit b Z hZI ((congrArg b (unitChange_c4 W x 0 y)).trans hc) hZ₃ hZ₄
  let L := AlgebraicClosure (RatFunc k)
  let f : RatFunc k →+* L := algebraMap _ _
  obtain ⟨V, he⟩ := exists_valuation_extension b f
  let w := V.valuation
  have hle (z : RatFunc k) (h : b z < 1) : w (f z) < 1 := by
    simpa only [Valuation.comap_apply,map_one] using
      (he.lt_iff_lt (x := z) (y := 1)).mp (by simpa only [map_one] using h)
  have hunit (z : RatFunc k) (h : b z = 1) : w (f z) = 1 := by
    simpa only [Valuation.comap_apply,map_one] using
      (he.eq_iff (r := z) (s := 1)).mp (by simpa only [map_one] using h)
  let T := Z.map f
  have hTI : T.IsIntegral w.valuationSubring := integral_map_of_valuation_equiv b w f he Z hZI
  have hT₂ : w T.b₂ = 1 := by rw [WeierstrassCurve.map_b₂]; exact hunit _ hZb
  have hT₃ : w T.a₃ < 1 := hle _ hZ₃
  have hT₄ : w T.a₄ < 1 := hle _ hZ₄
  have hT₆ : T.a₆ = 0 := by change f Z.a₆ = 0; rw [hZ₆,map_zero]
  obtain ⟨r,s,t,A,a,hr,hs,ht,hA,ha,e⟩ := split_from_centered_model w T hTI hT₂ hT₃ hT₄ hT₆
  let T' := unitChange r 0 t • T
  let g : T.toAffine.Point →+ (splitNodalCurve A a).toAffine.Point :=
    (pointCurveTransport e).comp
      ((changePointHom T' (unitChange 0 s 0)).comp (changePointHom T (unitChange r 0 t)))
  have hg (P : T.toAffine.Point) :
      pointGradientSize w (splitNodalCurve A a) (g P) = pointGradientSize w T P := by
    simp only [g, AddMonoidHom.comp_apply, pointGradientSize_transport]
    rw [pointGradientSize_change w T' (r := 0) (t := 0) (by simp) hs,
      pointGradientSize_change w T (s := 0) (t := t) hr.le (by simp)]
  have hΔ : (splitNodalCurve A a).Δ = f W.Δ := by
    rw [← e, unitChange_disc, unitChange_disc]
    change (Z.map f).Δ = f W.Δ
    rw [WeierstrassCurve.map_Δ, unitChange_disc]
  -- Values of nonzero base-field elements are powers of the uniformizer value.
  obtain ⟨π,hπ⟩ := exists_place_uniformizer v
  let q := w (f π)
  have hπ' : b π < 1 := by
    change placeValuation v π < 1
    rw [hπ, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by decide)
  have hq₀ : 0 < q := by
    have hπ₀ : π ≠ 0 := by
      intro h
      rw [h, map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    exact zero_lt_iff.mpr ((map_ne_zero w).2 ((map_ne_zero f).2 hπ₀))
  have hq₁ : q < 1 := hle π hπ'
  have hpower (z : RatFunc k) (hz : z ≠ 0) :
      w (f z) = q^(-WithZero.log (b z)) :=
    valuation_lift_uniformizer_power b w f he hπ hz
  have hda : w a = q^(discOrder v E) := by
    have hΔlog : (discOrder v E : ℤ) = -WithZero.log (b W.Δ) := by
      rw [discOrder_cast, hC]
    rw [← split_discriminant_valuation w hA ha, hΔ, hpower _ (C • E).isUnit_Δ.ne_zero,
      ← hΔlog, zpow_natCast]
  have ha₀ : a ≠ 0 := by
    intro hh
    exact (pow_ne_zero _ hq₀.ne') (by simpa only [hh,map_zero] using hda.symm)
  let ψ : E.toAffine.Point →+ (splitNodalCurve A a).toAffine.Point :=
    g.comp ((pointFieldExtension Z).comp ((changePointHom W D).comp (changePointHom E C)))
  let j (Q : E.toAffine.Point) : ℤ := -WithZero.log (pointGradientSize b W (changePointHom E C Q))
  have hgrad (Q : E.toAffine.Point) :
      pointGradientSize w (splitNodalCurve A a) (ψ Q) = q^(j Q) := by
    obtain ⟨z,hz,hz'⟩ := pointGradientSize_extension b w he Z (changePointHom W D (changePointHom E C Q))
    have hz₁ : b z = pointGradientSize b W (changePointHom E C Q) :=
      hz.trans (pointGradientSize_change b W (s := 0) (t := y) hx (by simp) (changePointHom E C Q))
    have hz₀ : z ≠ 0 := (map_ne_zero b).1 (hz₁ ▸ (pointGradientSize_pos b W (changePointHom E C Q)).ne')
    calc
      _ = pointGradientSize w T (pointFieldExtension Z (changePointHom W D (changePointHom E C Q))) := hg _
      _ = w (f z) := hz'.symm
      _ = q^(-WithZero.log (b z)) := hpower z hz₀
      _ = q^(j Q) := by rw [hz₁]
  let θ (Q : E.toAffine.Point) := splitPointWeight w hA (ψ Q)
  have hi (Q : E.toAffine.Point) :
      ∃ i : ℤ, (0 ≤ i ∧ i < discOrder v E) ∧ θ Q = q^i ∧
        j Q = min i ((discOrder v E : ℤ)-i) :=
    split_point_index w hA ha hq₀ hq₁ hm.1 hda (ψ Q) (hgrad Q)
  choose i hi hθ hj using hi
  apply circle_hom_of_component_indices hq₀.ne' (zpow_right_injective₀ hq₀ hq₁.ne)
    hm.1 θ i (fun Q => foldedGradient v (C • E) (changePointHom E C Q)) hθ
  · change splitPointWeight w hA (ψ 0) = 1
    rw [map_zero]
    rfl
  · intro P Q
    obtain ⟨m,n,hmn⟩ := split_chord_degree w hA ha ha₀ (ψ P) (ψ Q)
    exact ⟨m,n,by simpa only [← map_add, hda] using hmn⟩
  · exact hi
  · intro Q
    rw [foldedGradient, ← Int.cast_neg]
    change (j Q : ℝ) = _
    rw [hj, Int.cast_min, Int.cast_sub, Int.cast_natCast]

private theorem bernoulliTwo_folded (d a r : ℝ) (hd : 0 < d) (ha : a ∈ Set.Ico 0 1)
    (hr : r = min (a * d) ((1 - a) * d)) :
    d / 2 * periodizedBernoulli 2 (a : UnitAddCircle) = d / 12 - r * (d - r) / (2 * d) := by
  rw [periodizedBernoulli, AddCircle.liftIco_coe_apply (by simpa using ha), bernoulliFun_two, hr]
  rcases le_total (a * d) ((1 - a) * d) with h | h
  · rw [min_eq_left h]
    field_simp [hd.ne']
    <;> ring
  · rw [min_eq_right h]
    field_simp [hd.ne']
    <;> ring

private theorem localHeightData (k : Type u) [Field k] [Finite k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    ∃ t : Place k → E.toAffine.Point →+ UnitAddCircle,
      (∀ (v : Place k) (Q : E.toAffine.Point), multiplicativePlace v E →
        discOrder v E • t v Q = 0) ∧
      (∀ (v : Place k) (Q : E.toAffine.Point), multiplicativePlace v E → Q ≠ 0 →
        (discOrder v E : ℝ) / 2 * periodizedBernoulli 2 (t v Q) ≤ normalizedLocalHeight v E Q) := by
  classical
  have hex (v : Place k) : ∃ t : E.toAffine.Point →+ UnitAddCircle,
      (∀ (Q : E.toAffine.Point), multiplicativePlace v E → discOrder v E • t Q = 0) ∧
      (∀ (Q : E.toAffine.Point), multiplicativePlace v E → Q ≠ 0 →
        (discOrder v E : ℝ) / 2 * periodizedBernoulli 2 (t Q) ≤ normalizedLocalHeight v E Q) := by
    by_cases hm : multiplicativePlace v E
    · obtain ⟨C,hC⟩ := (minimalModel_spec v E).1
      obtain ⟨t,ht,hr⟩ := multiplicativeComponent v E C hC hm
      refine ⟨t, fun Q _ => ht Q, ?_⟩
      intro Q _ hQ
      obtain ⟨a,ha,hta,hra⟩ := hr Q
      have hd : 0 < (discOrder v E : ℝ) := by exact_mod_cast hm.1
      rw [hta, bernoulliTwo_folded _ a _ hd ha hra]
      cases Q with
      | zero => exact (hQ rfl).elim
      | some x y h =>
        rw [multiplicativeLocalHeight_formula v E C hC hm]
        linarith [localPoleDegree_nonneg v (changeX C x)]
    · exact ⟨0, fun _ h => (hm h).elim, fun _ h => (hm h).elim⟩
  choose t ho hb using hex
  exact ⟨t,ho,hb⟩

private noncomputable def weight (m : ℕ) : ℝ := 8 - m

private theorem weight_nonneg {m : ℕ} (hm : m ∈ range 8) : 0 ≤ weight m :=
  sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hm).le)

private theorem weight_sum : ∑ m ∈ range 8, weight m = 36 := by
  norm_num [weight, Finset.sum_range_succ]

private theorem weight_square_sum :
    ∑ m ∈ range 8, weight m * ((m : ℝ) + 1) ^ 2 = 540 := by
  norm_num [weight, Finset.sum_range_succ]

private theorem heightWeight (x : UnitAddCircle) :
    -(9 : ℝ) / 12 ≤ ∑ m ∈ range 8, weight m * periodizedBernoulli 2 ((m + 1) • x) := by
  rw [show -(9 : ℝ) / 12 = -((8 + 1 : ℕ) : ℝ) / 12 by norm_num]
  exact bernoulliTwo_weighted x 8

set_option maxHeartbeats 700000 in
open Finset in
private theorem height_bound_for_multiplier
    (hs : SzpiroInequality.{u}) (L : ℕ) (hL : 0 < L) (hL₁₂ : 12 ∣ L)
    (hLdiv : ∀ d : ℕ, 0 < d → d < 24 → d ∣ L)
    (k : Type u) [Field k] [Finite k] (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic]
    (hj : rationalDerivative E.j ≠ 0) (P : E.toAffine.Point) (hP : nonTorsion P) :
    (1 / (768 * (50 : ℝ) ^ (8 * L))) * minimalDiscriminantDegree E ≤ canonicalHeight P := by
  classical
  let F : ℝ := (50 : ℝ) ^ (8 * L)
  have hFpos : 0 < F := pow_pos (by norm_num) _
  change (1 / (768 * F)) * minimalDiscriminantDegree E ≤ canonicalHeight P
  obtain ⟨t, horder, hmult⟩ := localHeightData k E
  have hadd (v : Place k) (R : E.toAffine.Point) (hv : ¬multiplicativePlace v E)
      (hd : 0 < discOrder v E) (hR : (12 : ℕ) • R ≠ 0) :
      (discOrder v E : ℝ) / 12 ≤ normalizedLocalHeight v E ((12 : ℕ) • R) :=
    normalizedLocalHeight_additive v E
      (lt_of_le_of_ne (integral_c4_le_one (minimalModel_spec v E).2.1)
        (fun hc => hv ⟨hd, hc⟩)) R hR
  let localHeight (v : Place k) (Q : E.toAffine.Point) := normalizedLocalHeight v E Q
  have hsum (Q : E.toAffine.Point) :
      HasSum (fun v => (placeDegree v : ℝ) * localHeight v Q) (canonicalHeight Q) :=
    normalizedLocalHeight_hasSum E Q
  let Q := L • P
  let d (v : Place k) : ℝ := (placeDegree v : ℝ) * (discOrder v E : ℝ)
  let large (v : Place k) : Prop := multiplicativePlace v E ∧ 24 ≤ discOrder v E
  let smallDisc (v : Place k) : ℝ := if large v then 0 else d v
  let largeDisc (v : Place k) : ℝ := if large v then d v else 0
  let D := ∑' v, d v
  let A := ∑' v, smallDisc v
  let B := ∑' v, largeDisc v
  have hd₀ (v : Place k) : 0 ≤ d v := by dsimp [d]; positivity
  have hdF : (Function.support d).Finite := (discOrder_finiteSupport E).subset fun v h => by
    simp only [Function.mem_support] at h ⊢
    contrapose! h
    simp [d, h]
  have hAs : Summable smallDisc := summable_of_finite_support (hdF.subset fun v h => by
    simp only [Function.mem_support] at h ⊢
    contrapose! h
    by_cases hv : large v <;> simp [Function.mem_support, smallDisc, hv, h])
  have hBs : Summable largeDisc := summable_of_finite_support (hdF.subset fun v h => by
    simp only [Function.mem_support] at h ⊢
    contrapose! h
    by_cases hv : large v <;> simp [Function.mem_support, largeDisc, hv, h])
  have hD : minimalDiscriminantDegree E = D := by
    unfold minimalDiscriminantDegree
    dsimp only [D, d]
    simp_rw [← discOrder_cast, Int.cast_natCast]
  have hsplit : A + B = D := by
    rw [← hAs.tsum_add hBs]
    apply tsum_congr
    intro v
    by_cases hv : large v <;> simp [smallDisc, largeDisc, hv]
  have hD₀ : 0 ≤ D := tsum_nonneg hd₀
  have hA : D / 8 ≤ A := by
    by_cases hchar : (2 : k) = 0 ∨ (3 : k) = 0
    · have hb : (23 : ℝ) / 24 * B ≤ (5 : ℝ) / 6 * D :=
        smallChar_largeDisc_bound E hchar hj
      linarith
    · push Not at hchar
      have hcond (v : Place k) := localConductor_of_tame v E hchar.1 hchar.2
      let f (v : Place k) : ℝ := (placeDegree v : ℝ) * localConductor v E
      have hconductor (v : Place k) : f v ≤ smallDisc v + largeDisc v / 24 := by
        by_cases hv : large v
        · simp only [f, smallDisc, largeDisc, if_pos hv, (hcond v).2 hv.1, mul_one, zero_add]
          have h24 : (24 : ℝ) ≤ discOrder v E := by exact_mod_cast hv.2
          have hw : 0 ≤ (placeDegree v : ℝ) := Nat.cast_nonneg _
          apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 24)).2
          simpa only [d] using mul_le_mul_of_nonneg_left h24 hw
        · simpa [smallDisc, largeDisc, hv, f, d] using
            mul_le_mul_of_nonneg_left (hcond v).1 (Nat.cast_nonneg (α := ℝ) (placeDegree v))
      have hf₀ (v : Place k) : 0 ≤ f v :=
        mul_nonneg (Nat.cast_nonneg _) (localConductor_nonneg v E)
      have hfs : Summable f := summable_of_finite_support (hdF.subset fun v h => by
        simp only [Function.mem_support] at h ⊢
        contrapose! h
        have hv := hconductor v
        rw [show smallDisc v + largeDisc v / 24 = 0 by
          by_cases hlarge : large v <;> simp [smallDisc, largeDisc, hlarge, h]] at hv
        exact le_antisymm hv (hf₀ v))
      have hF : conductorDegree E = ∑' v, f v := rfl
      have hFs : conductorDegree E ≤ A + B / 24 := by
        rw [hF, ← tsum_div_const, ← hAs.tsum_add (hBs.div_const _)]
        exact hfs.tsum_le_tsum hconductor (hAs.add (hBs.div_const _))
      have hSz := hs k E hj
      rw [hD] at hSz
      linarith
  have hB : B ≤ 7 * D / 8 := by linarith
  have hQ (m : ℕ) : (m + 1 : ℕ) • Q ≠ 0 := by
    dsimp [Q]
    rw [← mul_nsmul]
    exact hP _ (Nat.mul_ne_zero hL.ne' (by positivity))
  have hsLocal (v : Place k) (hv : ¬large v) (m : ℕ) :
      (discOrder v E : ℝ) / 12 ≤ localHeight v ((m + 1 : ℕ) • Q) := by
    by_cases hmu : multiplicativePlace v E
    · have hdiv : discOrder v E ∣ L :=
        hLdiv _ hmu.1 (lt_of_not_ge fun h => hv ⟨hmu, h⟩)
      have hz : t v Q = 0 := by
        obtain ⟨r, hr⟩ := hdiv
        dsimp [Q]
        rw [map_nsmul, hr, mul_nsmul, horder v P hmu, nsmul_zero]
      have hh := hmult v _ hmu (hQ m)
      rw [map_nsmul, hz, nsmul_zero, bernoulliTwo_zero] at hh
      linarith
    · by_cases hd : discOrder v E = 0
      · exact normalizedLocalHeight_of_good v E hd _ (hQ m)
      obtain ⟨r, hr⟩ := hL₁₂
      have heq : (m + 1 : ℕ) • Q = (12 : ℕ) • ((m + 1 : ℕ) • (r • P)) := by
        dsimp [Q]
        simp only [hr, ← mul_nsmul]
        congr 1
        ring
      rw [heq]
      exact hadd _ _ hmu (Nat.pos_of_ne_zero hd) (heq ▸ hQ m)
  let localWeight (v : Place k) : ℝ :=
    ∑ m ∈ range 8, weight m * ((placeDegree v : ℝ) * localHeight v ((m + 1 : ℕ) • Q))
  have hloc (v : Place k) : 3 * smallDisc v - (9 / 24) * largeDisc v ≤ localWeight v := by
    by_cases hv : large v
    · have hmu := hv.1
      simp only [smallDisc, largeDisc, if_pos hv, mul_zero, zero_sub]
      have hbw := heightWeight (t v Q)
      have hp : 0 ≤ d v / 2 := by positivity [hd₀ v]
      calc
        -(9 / 24 * d v) = d v / 2 * (-9 / 12) := by ring
        _ ≤ d v / 2 *
            (∑ m ∈ range 8, weight m * periodizedBernoulli 2 ((m + 1 : ℕ) • t v Q)) :=
          mul_le_mul_of_nonneg_left hbw hp
        _ ≤ localWeight v := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro m hm
          rw [mul_left_comm, show d v / 2 = (placeDegree v : ℝ) * ((discOrder v E : ℝ) / 2) by
            dsimp [d]; ring, mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            (weight_nonneg hm)
          simpa only [map_nsmul] using hmult v _ hmu (hQ m)
    · simp only [smallDisc, largeDisc, if_neg hv, mul_zero, sub_zero]
      calc
        3 * d v = (∑ m ∈ range 8, weight m) * (d v / 12) := by rw [weight_sum]; ring
        _ ≤ localWeight v := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro m hm
          rw [show d v / 12 = (placeDegree v : ℝ) * ((discOrder v E : ℝ) / 12) by
            dsimp [d]; ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hsLocal v hv m) (Nat.cast_nonneg _)) (weight_nonneg hm)
  have hweighted : HasSum localWeight (∑ m ∈ range 8, weight m * canonicalHeight ((m + 1 : ℕ) • Q)) :=
    hasSum_sum fun m _ => (hsum _).mul_left (weight m)
  have hlower := ((hAs.mul_left 3).sub (hBs.mul_left (9 / 24))).tsum_le_tsum hloc hweighted.summable
  rw [hweighted.tsum_eq, (hAs.mul_left 3).tsum_sub (hBs.mul_left (9 / 24)),
    tsum_mul_left, tsum_mul_left] at hlower
  change 3 * A - 9 / 24 * B ≤ _ at hlower
  have hP₀ := canonicalHeight_nonneg E P
  have hupper (m : ℕ) (hm : m ∈ range 8) :
      canonicalHeight ((m + 1 : ℕ) • Q) ≤ F * canonicalHeight P := by
    have hm' : m + 1 ≤ 8 := Nat.succ_le_of_lt (mem_range.mp hm)
    let j : ℕ := (m + 1) * L
    have hpoint : j • P = (m + 1 : ℕ) • Q := by
      dsimp only [j, Q]
      rw [Nat.mul_comm (m + 1) L, mul_nsmul]
    have hp : (50 : ℝ) ^ j ≤ F :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right L hm')
    have hjbound : canonicalHeight (j • P) ≤ (50 : ℝ) ^ j * canonicalHeight P :=
      canonicalHeight_nsmul_upper E P j
    rw [← hpoint]
    calc
      canonicalHeight (j • P) ≤ (50 : ℝ) ^ j * canonicalHeight P := hjbound
      _ ≤ F * canonicalHeight P := mul_le_mul_of_nonneg_right hp hP₀
  have hweightedUpper :
      (∑ m ∈ range 8, weight m * canonicalHeight ((m + 1 : ℕ) • Q)) ≤
        36 * (F * canonicalHeight P) := by
    calc
      _ ≤ ∑ m ∈ range 8, weight m * (F * canonicalHeight P) :=
        Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hupper m hm) (weight_nonneg hm)
      _ = _ := by rw [← Finset.sum_mul, weight_sum]
  have hfinal : 3 / 64 * D ≤ 36 * (F * canonicalHeight P) := by linarith
  rw [hD, div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 768) hFpos)).2
  calc
    D = (64 / 3 : ℝ) * (3 / 64 * D) := by ring
    _ ≤ (64 / 3 : ℝ) * (36 * (F * canonicalHeight P)) :=
      mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = _ := by ring

end OMA.S_mo_169116

open OMA.S_mo_169116 in
theorem OMA.solution : type_of% @OMA.S_mo_169116.main := by
  intro hs
  let L : ℕ := Nat.factorial 23
  refine ⟨1 / (768 * (50 : ℝ) ^ (8 * L)), div_pos one_pos (mul_pos (by norm_num) (pow_pos (by norm_num) _)), ?_⟩
  intro k _ _ E _ hj P hP
  exact height_bound_for_multiplier hs L (Nat.factorial_pos _) (Nat.dvd_factorial (by decide) (by decide))
    (fun d hd hd' => Nat.dvd_factorial hd (Nat.lt_succ_iff.mp hd')) k E hj P hP
