import OMAStatements.S_mo_440673
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Ordinary divergence and Borel summation for a Gaussian integral

Source: https://mathoverflow.net/questions/440673
Credit: @samuelmichelich
Agent: codex
Model: gpt-6.2-astra

Expand the Gaussian against the geometric series before the outer Laplace integration.
The normalized Hermite coefficients reduce to partial sums of an exponential at the
nonzero pole of the geometric factor. Their limit is nonzero, which forces ordinary
divergence after restoring the factorial. The complex germ has a bounded continuation
through the positive sector, and its Laplace integral gives the exact Borel sum. The
posted square-root scaling changes the denominator slope. Strict monotonicity detects
the error, while a Taylor estimate gives the large-rate asymptotic meaning.

Completing the square identifies Baalrud's incomplete plasma dispersion function.
All special-function evaluations concern real pole-free integration. Wiki method
credits are retained beside the relevant helpers.
-/

namespace MO440673

noncomputable section

def gaussCoeff (c : ℝ) (j : ℕ) : ℝ :=
  if Even j then (-c) ^ (j / 2) / (j / 2).factorial else 0

def coeff (c k : ℝ) (n : ℕ) : ℝ :=
  ∑ ij ∈ Finset.antidiagonal n, gaussCoeff c ij.1 * (-k) ^ ij.2

def hermiteCoeff (c b y : ℝ) (n : ℕ) : ℝ :=
  ∑ ij ∈ Finset.antidiagonal n, gaussCoeff c ij.1 * (-b * y) ^ ij.2 / ij.2.factorial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/proofs/mo-451831.lean#L240-L243 (via LTS Wiki)
-- CydeWeys, declaration 513541, adapted with qualified names.
private theorem real_exp_hasSum (z : ℝ) :
    HasSum (fun n : ℕ => z ^ n / n.factorial) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem gauss_hasSum (c x : ℝ) :
    HasSum (fun n => gaussCoeff c n * x ^ n) (Real.exp (-c * x ^ 2)) := by
  have he : HasSum (fun n : ℕ => gaussCoeff c (2 * n) * x ^ (2 * n))
      (Real.exp (-c * x ^ 2)) := by
    refine (real_exp_hasSum (-c * x ^ 2)).congr_fun fun n => ?_
    have hdiv : 2 * n / 2 = n := by omega
    change gaussCoeff c (2 * n) * x ^ (2 * n) = (-c * x ^ 2) ^ n / n.factorial
    rw [gaussCoeff, if_pos (even_two_mul n), hdiv, mul_pow, pow_mul]
    ring
  have ho : HasSum (fun n : ℕ => gaussCoeff c (2 * n + 1) * x ^ (2 * n + 1)) 0 := by
    refine (hasSum_zero (β := ℕ) (α := ℝ)).congr_fun fun n => ?_
    have hn : ¬ Even (2 * n + 1) := by
      rintro ⟨k, hk⟩
      omega
    simp [gaussCoeff, hn]
  have h := HasSum.even_add_odd (f := fun n => gaussCoeff c n * x ^ n) he ho
  simpa only [add_zero] using h

private theorem convolution_hasSum (a b : ℕ → ℝ) (x A B : ℝ)
    (ha : HasSum (fun i => a i * x ^ i) A) (hb : HasSum (fun j => b j * x ^ j) B) :
    HasSum (fun n : ℕ => (∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2) * x ^ n)
      (A * B) := by
  have ha' : Summable (fun i => ‖a i * x ^ i‖) := summable_norm_iff.mpr ha.summable
  have hb' : Summable (fun j => ‖b j * x ^ j‖) := summable_norm_iff.mpr hb.summable
  rw [← ha.tsum_eq, ← hb.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha' hb']
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm ha' hb').of_norm.hasSum.congr_fun
    fun n => ?_
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

theorem coeff_hasSum (c k x : ℝ) (hx : |k * x| < 1) :
    HasSum (fun n => coeff c k n * x ^ n) (Real.exp (-c * x ^ 2) / (1 + k * x)) := by
  have hg : HasSum (fun n : ℕ => (-k) ^ n * x ^ n) (1 + k * x)⁻¹ := by
    have h : |(-k) * x| < 1 := by simpa only [neg_mul, abs_neg] using hx
    have hgeom := hasSum_geometric_of_abs_lt_one h
    have hden : 1 - (-k) * x = 1 + k * x := by ring
    rw [hden] at hgeom
    exact hgeom.congr_fun fun n => (mul_pow (-k) x n).symm
  simpa only [coeff, div_eq_mul_inv] using
    convolution_hasSum (gaussCoeff c) (fun n => (-k) ^ n) x _ _ (gauss_hasSum c x) hg

theorem hermiteCoeff_hasSum (c b y x : ℝ) :
    HasSum (fun n => hermiteCoeff c b y n * x ^ n) (Real.exp (-c * x ^ 2 - b * y * x)) := by
  have h : HasSum (fun n : ℕ => ((-b * y) ^ n / n.factorial) * x ^ n)
      (Real.exp ((-b * y) * x)) := by
    refine (real_exp_hasSum ((-b * y) * x)).congr_fun fun n => ?_
    change ((-b * y) ^ n / n.factorial) * x ^ n = ((-b * y) * x) ^ n / n.factorial
    rw [mul_pow]
    ring
  have hg := convolution_hasSum (gaussCoeff c) (fun n => (-b * y) ^ n / n.factorial)
    x _ _ (gauss_hasSum c x) h
  rw [← Real.exp_add] at hg
  simpa only [hermiteCoeff, div_eq_mul_inv, mul_assoc, sub_eq_add_neg, neg_mul] using hg

end
end MO440673

open MeasureTheory Set Finset
namespace MO440673

/-- The positive-rate gamma moment specializes at a=1 to the independently verified
factorial moment of kent234535. The general rate below uses Mathlib's gamma integral. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/proofs/arxiv-2305.14248.lean#L86-L112 (via LTS Wiki)
theorem scaled_gamma_moment (a : ℝ) (ha : 0 < a) (k : ℕ) :
    (∫ y : ℝ in Ioi 0, y^k * Real.exp (-(a*y))) = (k.factorial : ℝ)/a^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a:=(k:ℝ)+1) (r:=a) (by positivity) ha
  simp only [add_sub_cancel_right,Real.rpow_natCast,Real.Gamma_nat_eq_factorial] at h
  rw [
    ← Nat.cast_add_one,Real.rpow_natCast] at h
  simpa [div_pow,div_eq_mul_inv,mul_comm] using h

theorem integrable_gamma_moment (a : ℝ) (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun y : ℝ => y^k * Real.exp (-(a*y))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(1:ℝ)) (s:=(k:ℝ))
    (show -1 < (k:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) k]) one_pos ha
  simpa only [Real.rpow_one,Real.rpow_natCast,neg_mul] using h

/-- Exact Laplace transform of the normalized physicists' Hermite coefficient. -/
theorem integrated_hermite_coefficient (a b c : ℝ) (ha : 0 < a) (n : ℕ) :
    (∫ y : ℝ in Ioi 0, Real.exp (-(a*y)) * hermiteCoeff c b y n) =
      coeff c (b/a) n / a := by
  let q (ij : ℕ × ℕ) : ℝ := gaussCoeff c ij.1 * (-b)^ij.2 / (ij.2.factorial : ℝ)
  let m (ij : ℕ × ℕ) (y : ℝ) := q ij * (y^ij.2 * Real.exp (-(a*y)))
  have hfun (y : ℝ) : Real.exp (-(a*y)) * hermiteCoeff c b y n =
      ∑ ij ∈ Finset.antidiagonal n, m ij y := by
    rw [hermiteCoeff,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij _
    dsimp only [m,q]
    rw [mul_pow]
    ring
  simp_rw [hfun]
  rw [integral_finsetSum _ (fun ij _ => (integrable_gamma_moment a ha ij.2).const_mul (q ij))]
  unfold coeff
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ij _
  rw [integral_const_mul,scaled_gamma_moment a ha]
  dsimp only [q]
  have hn : (ij.2.factorial : ℝ) ≠ 0 := by positivity
  rw [← neg_div,div_pow,pow_succ]
  field_simp

/-- Standard physicists' convention, equivalently generated by exp(2zx−x²). -/
noncomputable def physicistsHermite (n : ℕ) (z : ℝ) : ℝ :=
  n.factorial * hermiteCoeff 1 (-2*z) 1 n

theorem source_coefficient (a b : ℝ) (ha : 0 < a) (n : ℕ) :
    (∫ y : ℝ in Ioi 0, physicistsHermite n (-b*y/2) * Real.exp (-(a*y))) =
      (n.factorial : ℝ) * (coeff 1 (b/a) n / a) := by
  rw [← integrated_hermite_coefficient a b 1 ha, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  have h : hermiteCoeff 1 (-2*(-b*y/2)) 1 n = hermiteCoeff 1 b y n := by
    simp only [hermiteCoeff, mul_one]
    have : -(-2 * (-b*y/2)) = -b*y := by ring
    rw [this]
  simp only [physicistsHermite,h]
  ring

end MO440673

open Finset Filter
open scoped BigOperators Topology

namespace MO440673

/-- Divide out the geometric coefficient to expose a partial exponential sum. -/
theorem coeff_geometric_factor (c k : ℝ) (hk : k ≠ 0) (n : ℕ) :
    coeff c k n = (-k)^n *
      ∑ j ∈ range (n+1), gaussCoeff c j * ((-k)⁻¹)^j := by
  rw [coeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  change gaussCoeff c j * (-k)^(n-j) = (-k)^n * (gaussCoeff c j * ((-k)⁻¹)^j)
  rw [pow_sub₀ (-k) (neg_ne_zero.mpr hk) hjn, inv_pow]
  ring

private theorem cancel_laplace_scaling (F A B D P : ℝ)
    (hF : F ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0) :
    F * (A * P) / (B * D) * (D * ((B / A) / F)) = P := by
  field_simp [hF, hA, hB, hD] <;> ring

/-- The ordinary formal Laplace series diverges even if the Gaussian coefficient
is evaluated with an arbitrary real parameter c. -/
theorem not_summable_laplace_terms (c k D : ℝ) (hk : 0 < k) (hD : 0 < D) :
    ¬ Summable (fun n : ℕ => (n.factorial : ℝ) * coeff c k n / D^(n+1)) := by
  intro hsum
  let P (n : ℕ) := ∑ j ∈ range (n+1), gaussCoeff c j * ((-k)⁻¹)^j
  let T (n : ℕ) := (n.factorial : ℝ) * coeff c k n / D^(n+1)
  let R (n : ℕ) := D * ((D / (-k))^n / (n.factorial : ℝ))
  have hP : Tendsto P atTop (𝓝 (Real.exp (-c * ((-k)⁻¹)^2))) :=
    (gauss_hasSum c ((-k)⁻¹)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hT : Tendsto T atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa only [R, mul_zero] using (tendsto_const_nhds (x := D)).mul
      (FloorSemiring.tendsto_pow_div_factorial_atTop (D / (-k)))
  have hcancel (n : ℕ) : T n * R n = P n := by
    dsimp only [T, R, P]
    rw [coeff_geometric_factor c k hk.ne' n, div_pow, pow_succ]
    apply cancel_laplace_scaling
    · exact_mod_cast Nat.factorial_ne_zero n
    · exact pow_ne_zero _ (neg_ne_zero.mpr hk.ne')
    · exact pow_ne_zero _ hD.ne'
    · exact hD.ne'
  have hzero : Tendsto P atTop (𝓝 0) := by
    have hprod : Tendsto (fun n => T n * R n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hT.mul hR
    exact hprod.congr' (Eventually.of_forall hcancel)
  exact (Real.exp_ne_zero _) (tendsto_nhds_unique hP hzero)

end MO440673

open MeasureTheory Set

namespace MO440673

noncomputable section

def integralValue (a b c d : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, Real.exp (-c*x^2+d*x)/(a+b*x)

/-- The real pole-free branch of the incomplete plasma dispersion function of
S. D. Baalrud, "The incomplete plasma dispersion function: properties and application
to waves in bounded plasmas", Eq. (1). Here the applications satisfy w < ν. -/
def incompletePlasma (ν w : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * ∫ u : ℝ in Ioi ν, Real.exp (-(u^2))/(u-w)

/-- The complementary error function, NIST DLMF 7.2.2. -/
def erfcReal (ν : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ u : ℝ in Ioi ν, Real.exp (-(u^2))

/-- The exponential integral on positive real inputs, NIST DLMF 6.2.1. -/
def expIntegralE1 (L : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi L, Real.exp (-u)/u

private theorem closed_affine_halfline (g : ℝ → ℝ) (s L : ℝ) (hs : 0 < s) :
    (∫ x : ℝ in Ioi 0, g (s*x+L)) = s⁻¹ * ∫ u : ℝ in Ioi L, g u := by
  have hshift : (∫ y : ℝ in Ioi 0, g (y+L)) = ∫ z : ℝ in Ioi L, g z := by
    calc
      _ = ∫ y : ℝ, (Ioi L).indicator g (y+L) := by
        rw [← integral_indicator measurableSet_Ioi]
        apply integral_congr_ae
        filter_upwards with y
        by_cases h : 0 < y
        · have h' : L < y+L := by linarith
          simp [Set.indicator, h, h']
        · have h' : ¬L < y+L := by linarith
          simp [Set.indicator, h, h']
      _ = ∫ z : ℝ, (Ioi L).indicator g z := integral_add_right_eq_self _ L
      _ = _ := integral_indicator measurableSet_Ioi
  simpa only [mul_zero, smul_eq_mul, hshift] using
    (integral_comp_mul_left_Ioi (fun y : ℝ => g (y+L)) 0 hs)

private theorem closed_square (c d x : ℝ) (hc : 0 < c) :
    -c*x^2+d*x =
      d^2/(4*c) + -((Real.sqrt c*x+ -d/(2*Real.sqrt c))^2) := by
  let s := Real.sqrt c
  have hs : 0 < s := Real.sqrt_pos.2 hc
  have hs2 : s^2=c := Real.sq_sqrt hc.le
  have h : -(s^2)*x^2+d*x = d^2/(4*s^2) + -((s*x+ -d/(2*s))^2) := by
    field_simp [hs.ne'] <;> ring
  simpa only [hs2] using h

theorem plasma_pole_below (a b c d : ℝ) (hc : 0 < c) (hab : 0 < a/b) :
    -d/(2*Real.sqrt c)-a*Real.sqrt c/b < -d/(2*Real.sqrt c) := by
  have h : 0 < a*Real.sqrt c/b := by
    calc
      0 < (a/b)*Real.sqrt c := mul_pos hab (Real.sqrt_pos.2 hc)
      _ = _ := by ring
  linarith

theorem closed_gaussian_plasma (a b c d : ℝ) (hc : 0 < c)
    (hb : b ≠ 0) (_hab : 0 < a/b) :
    integralValue a b c d =
      Real.sqrt Real.pi * Real.exp (d^2/(4*c))/b *
        incompletePlasma (-d/(2*Real.sqrt c)) (-d/(2*Real.sqrt c)-a*Real.sqrt c/b) := by
  let s := Real.sqrt c
  let L := -d/(2*s)
  let w := L-a*s/b
  let A := Real.exp (d^2/(4*c))
  let g := fun u : ℝ => Real.exp (-(u^2))/(u-w)
  have hs : 0 < s := Real.sqrt_pos.2 hc
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  change integralValue a b c d = Real.sqrt Real.pi*A/b * incompletePlasma L w
  calc
    _ = ∫ x : ℝ in Ioi 0, (A/(b/s)) * g (s*x+L) := by
      unfold integralValue
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      have hden : a+b*x=(b/s)*(s*x+L-w) := by
        dsimp only [w]
        field_simp [hs.ne', hb] <;> ring
      have hexp : -c*x^2+d*x = d^2/(4*c) + -((s*x+L)^2) := closed_square c d x hc
      change Real.exp (-c*x^2+d*x)/(a+b*x) =
        (A/(b/s)) * (Real.exp (-((s*x+L)^2))/(s*x+L-w))
      rw [hexp, Real.exp_add, hden]
      dsimp only [A]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (A/(b/s)) * (s⁻¹ * ∫ u : ℝ in Ioi L, g u) := by
      rw [integral_const_mul, closed_affine_halfline g s L hs]
    _ = _ := by
      change (A/(b/s)) * (s⁻¹ * ∫ u : ℝ in Ioi L, g u) =
        Real.sqrt Real.pi*A/b * ((Real.sqrt Real.pi)⁻¹ * ∫ u : ℝ in Ioi L, g u)
      field_simp [hs.ne', hb, hpi.ne'] <;> ring

theorem closed_gaussian_erfc (a c d : ℝ) (hc : 0 < c) (ha : a ≠ 0) :
    integralValue a 0 c d = Real.sqrt Real.pi * Real.exp (d^2/(4*c)) /
        (2*a*Real.sqrt c) * erfcReal (-d/(2*Real.sqrt c)) := by
  let s := Real.sqrt c
  let L := -d/(2*s)
  let A := Real.exp (d^2/(4*c))
  let g := fun u : ℝ => Real.exp (-(u^2))
  have hs : 0 < s := Real.sqrt_pos.2 hc
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  change integralValue a 0 c d = Real.sqrt Real.pi*A/(2*a*s) * erfcReal L
  calc
    _ = ∫ x : ℝ in Ioi 0, (A/a)*g (s*x+L) := by
      unfold integralValue
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      have hexp : -c*x^2+d*x = d^2/(4*c) + -((s*x+L)^2) := closed_square c d x hc
      simp only [zero_mul, add_zero, hexp, Real.exp_add, A, g, div_eq_mul_inv]
      ring
    _ = (A/a) * (s⁻¹ * ∫ u : ℝ in Ioi L, g u) := by
      rw [integral_const_mul, closed_affine_halfline g s L hs]
    _ = _ := by
      change (A/a) * (s⁻¹ * ∫ u : ℝ in Ioi L, g u) =
        Real.sqrt Real.pi*A/(2*a*s) * ((2/Real.sqrt Real.pi) * ∫ u : ℝ in Ioi L, g u)
      field_simp [ha, hs.ne', hpi.ne'] <;> ring

theorem closed_exponential_E1 (a b d : ℝ) (hd : d < 0) (hb : b ≠ 0)
    (_hab : 0 < a/b) :
    integralValue a b 0 d =
      Real.exp ((-d)*(a/b))/b * expIntegralE1 ((-d)*(a/b)) := by
  let s := -d
  let L := s*(a/b)
  let g := fun u : ℝ => Real.exp (-u)/u
  have hs : 0 < s := neg_pos.mpr hd
  change integralValue a b 0 d = Real.exp L/b * expIntegralE1 L
  calc
    _ = ∫ x : ℝ in Ioi 0, (Real.exp L/(b/s)) * g (s*x+L) := by
      unfold integralValue
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      have hden : a+b*x=(b/s)*(s*x+L) := by
        dsimp only [L]
        field_simp [hs.ne', hb] <;> ring
      have hexp : d*x=L + -(s*x+L) := by dsimp only [s]; ring
      simp only [neg_zero, zero_mul, zero_add, hexp, Real.exp_add, hden, g,
        div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (Real.exp L/(b/s)) * (s⁻¹ * ∫ u : ℝ in Ioi L, g u) := by
      rw [integral_const_mul, closed_affine_halfline g s L hs]
    _ = _ := by
      change (Real.exp L/(b/s)) * (s⁻¹ * ∫ u : ℝ in Ioi L, g u) =
        Real.exp L/b * ∫ u : ℝ in Ioi L, g u
      field_simp [hs.ne', hb] <;> ring

theorem closed_exponential_elementary (a d : ℝ) (hd : d < 0) (ha : a ≠ 0) :
    integralValue a 0 0 d = -1/(a*d) := by
  simp only [integralValue, neg_zero, zero_mul, zero_add, add_zero]
  rw [integral_div, integral_exp_mul_Ioi hd]
  simp only [mul_zero, Real.exp_zero]
  field_simp [ha, hd.ne] <;> ring

end
end MO440673

open Filter MeasureTheory Set
open scoped Topology

namespace MO440673
noncomputable section

/-- The term printed after integrating the Hermite expansion, with D=-d and
r the scale on x in the generating function. Gamma(n+1)/n! is one. -/
def sourceTerm (a b r D : ℝ) (n : ℕ) : ℝ :=
  r^n / D^(n+1) * ∫ y : ℝ in Ioi 0, physicistsHermite n (-b*y/2) * Real.exp (-(a*y))

def borelReal (a b r D s : ℝ) : ℝ :=
  Real.exp (-((r*s/D)^2)) / (a*D*(1+(b/a)*(r*s/D)))

theorem sourceTerm_eq (a b r D : ℝ) (ha : 0 < a) (n : ℕ) :
    sourceTerm a b r D n = (n.factorial : ℝ) * coeff 1 (b/a) n * r^n / (a * D^(n+1)) := by
  rw [sourceTerm,source_coefficient a b ha]
  ring

theorem sourceTerm_diverges (a b r D : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hD : 0 < D) :
    ¬ Summable (sourceTerm a b r D) := by
  intro h
  apply not_summable_laplace_terms 1 (b/a) (D/r) (div_pos hb ha) (div_pos hD hr)
  apply (h.mul_left (a*r)).congr
  intro n
  rw [sourceTerm_eq a b r D ha,div_pow,pow_succ r]
  field_simp
  <;> ring

theorem borel_hasSum (a b r D s : ℝ) (ha : 0 < a) (hD : 0 < D)
    (hs : |(b/a)*(r*s/D)| < 1) :
    HasSum (fun n : ℕ => sourceTerm a b r D n * s^n / n.factorial) (borelReal a b r D s) := by
  have h := (coeff_hasSum 1 (b/a) (r*s/D) hs).mul_left (a*D)⁻¹
  have hv : (a*D)⁻¹ * (Real.exp (-1*(r*s/D)^2)/(1+(b/a)*(r*s/D))) = borelReal a b r D s := by
    simp only [borelReal,neg_one_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hv] at h
  refine h.congr_fun fun n => ?_
  rw [sourceTerm_eq a b r D ha, div_pow, mul_pow,pow_succ]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem borel_nonneg_and_le (a b r D s : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hD : 0 < D) (hs : 0 ≤ s) :
    0 ≤ borelReal a b r D s ∧ borelReal a b r D s ≤ (a*D)⁻¹ := by
  have hden : 0 < a*D*(1+(b/a)*(r*s/D)) := by positivity
  have hpow : Real.exp (-((r*s/D)^2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  refine ⟨div_nonneg (Real.exp_pos _).le hden.le, ?_⟩
  rw [borelReal,div_le_iff₀ hden, ← mul_assoc,inv_mul_cancel₀ (mul_pos ha hD).ne',one_mul]
  exact hpow.trans (le_add_of_nonneg_right (by positivity))

theorem borel_integrable (a b r D : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hD : 0 < D) :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * borelReal a b r D s) (Ioi 0) := by
  have hbase := (integrableOn_exp_neg_Ioi 0).mul_const ((a*D)⁻¹)
  apply hbase.mono'
  · apply Measurable.aestronglyMeasurable; unfold borelReal; fun_prop
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
  obtain ⟨hn,hb'⟩ := borel_nonneg_and_le a b r D s ha hb hr hD hs.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hn)]
  exact mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le

theorem borel_sum_integral (a b r D : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hD : 0 < D) :
    (∫ s : ℝ in Ioi 0, Real.exp (-s)*borelReal a b r D s) = integralValue a (b*r) (r^2) (-D) := by
  let f := fun s : ℝ => Real.exp (-s)*borelReal a b r D s
  have hsub := integral_comp_mul_left_Ioi' f 0 hD
  rw [mul_zero,smul_eq_mul] at hsub
  change (∫ s : ℝ in Ioi 0, f s) = _
  rw [← hsub, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only [f,borelReal]
  have hres : r*(D*x)/D = r*x := by field_simp
  have hx0 : 0 < x := hx
  have hden : 0 < a+(b*r)*x := by positivity
  rw [hres]
  have he : -(r^2)*x^2+ -D*x = -(D*x) + -((r*x)^2) := by ring
  rw [he,Real.exp_add]
  field_simp
  <;> ring

theorem hermite_generating (z x : ℝ) :
    HasSum (fun n : ℕ => physicistsHermite n z * x^n / n.factorial) (Real.exp (2*z*x-x^2)) := by
  have h := hermiteCoeff_hasSum 1 (-2*z) 1 x
  have harg : -1*x^2 - (-2*z)*1*x = 2*z*x-x^2 := by ring
  rw [harg] at h
  apply h.congr_fun
  intro n
  rw [physicistsHermite]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end
end MO440673

open Set MeasureTheory Filter

namespace MO440673

private theorem denominator_abs_lower {a b x : ℝ}
    (hab : b = 0 ∨ 0 < a / b) (hx : 0 ≤ x) : |a| ≤ |a + b * x| := by
  rcases hab with rfl | h
  · simp
  rcases div_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hbx := mul_nonneg hb.le hx
    rw [abs_of_nonneg ha.le, abs_of_nonneg (add_nonneg ha.le hbx)]
    linarith
  · have hbx := mul_nonpos_of_nonpos_of_nonneg hb.le hx
    rw [abs_of_nonpos ha.le, abs_of_nonpos (add_nonpos ha.le hbx)]
    linarith

private theorem integrable_numerator {c d : ℝ} (hcd : 0 < c ∨ c = 0 ∧ d < 0) :
    IntegrableOn (fun x : ℝ => Real.exp (-c * x ^ 2 + d * x)) (Ioi 0) := by
  rcases hcd with hc | ⟨rfl, hd⟩
  · let M := (d + 1) ^ 2 / (4 * c)
    have hM (x : ℝ) : -c * x ^ 2 + (d + 1) * x ≤ M := by
      dsimp [M]
      apply (le_div_iff₀ (by positivity : 0 < 4 * c)).mpr
      nlinarith [sq_nonneg (2 * c * x - (d + 1))]
    apply ((integrableOn_exp_neg_Ioi 0).const_mul (Real.exp M)).mono' (by fun_prop)
    apply Eventually.of_forall
    intro x
    change ‖Real.exp (-c * x ^ 2 + d * x)‖ ≤ Real.exp M * Real.exp (-x)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
    linarith [hM x]
  · simpa using integrableOn_exp_mul_Ioi hd 0

private theorem exponent_nonnegative_tail {c d : ℝ} (hcd : ¬ (0 < c ∨ c = 0 ∧ d < 0)) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x > T, 0 ≤ -c * x ^ 2 + d * x := by
  have hc : c ≤ 0 := le_of_not_gt fun h => hcd (Or.inl h)
  rcases lt_or_eq_of_le hc with hc' | rfl
  · refine ⟨max 1 ((-d) / (-c)), le_max_left _ _, fun x hx => ?_⟩
    have hx' : 0 ≤ x := by linarith [le_max_left 1 ((-d) / (-c))]
    have hb : -d ≤ x * (-c) := (div_le_iff₀ (neg_pos.mpr hc')).mp
      ((le_max_right 1 ((-d) / (-c))).trans hx.le)
    have hprod := mul_nonneg hx' (show 0 ≤ x * (-c) + d by linarith)
    nlinarith only [hprod]
  · have hd : 0 ≤ d := le_of_not_gt fun h => hcd (Or.inr ⟨rfl, h⟩)
    exact ⟨1, le_rfl, fun x hx => by simpa using mul_nonneg hd (show 0 ≤ x by linarith)⟩

/-- On a real half-line free of poles, these and only these parameters give
an absolutely integrable Gaussian-linear fraction. -/
theorem integrableOn_gaussian_fraction_iff (a b c d : ℝ) (ha : a ≠ 0)
    (hab : b = 0 ∨ 0 < a / b) :
    IntegrableOn (fun x : ℝ => Real.exp (-c * x ^ 2 + d * x) / (a + b * x)) (Ioi 0) ↔
      0 < c ∨ c = 0 ∧ d < 0 := by
  constructor
  · intro H
    by_contra hcd
    obtain ⟨T, hT, htail⟩ := exponent_nonnegative_tail hcd
    have Hint := H.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ T by linarith))
    apply not_integrableOn_Ioi_inv (a := T)
    apply (Hint.norm.const_mul (|a| + |b|)).mono' measurable_inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxT : T < x := hx
    have hx1 : 1 ≤ x := hT.trans hxT.le
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hden : 0 < |a + b * x| :=
      (abs_pos.mpr ha).trans_le (denominator_abs_lower hab hx0.le)
    have hu : |a + b * x| ≤ (|a| + |b|) * x := by
      calc
        |a + b * x| ≤ |a| + |b * x| := abs_add_le _ _
        _ = |a| + |b| * x := by rw [abs_mul, abs_of_pos hx0]
        _ ≤ (|a| + |b|) * x := by
          rw [add_mul]
          linarith [le_mul_of_one_le_right (abs_nonneg a) hx1]
    have he : 1 ≤ Real.exp (-c * x ^ 2 + d * x) := Real.one_le_exp (htail x hxT)
    change ‖x⁻¹‖ ≤ (|a| + |b|) * ‖Real.exp (-c * x ^ 2 + d * x) / (a + b * x)‖
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos hx0, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.exp_pos _), ← one_div, ← mul_div_assoc]
    apply (div_le_div_iff₀ hx0 hden).mpr
    rw [one_mul]
    exact hu.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (add_nonneg (abs_nonneg a) (abs_nonneg b)) he) hx0.le)
  · intro hcd
    have H := integrable_numerator hcd
    apply (H.mul_const |a|⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change ‖Real.exp (-c * x ^ 2 + d * x) / (a + b * x)‖ ≤
      Real.exp (-c * x ^ 2 + d * x) * |a|⁻¹
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr ha)
      (denominator_abs_lower hab (Set.mem_Ioi.mp hx).le)

end MO440673

open MeasureTheory Set
open scoped ENNReal

namespace MO440673

/-- A pole anywhere on the closed positive ray obstructs ordinary integration,
including a pole at the endpoint zero. -/
theorem not_integrableOn_at_pole (a b c d : ℝ) (hb : b ≠ 0) (hpole : 0 ≤ -a/b) :
    ¬ IntegrableOn (fun x : ℝ => Real.exp (-c*x^2+d*x)/(a+b*x)) (Ioi 0) := by
  let r := -a/b
  let f := fun x : ℝ => Real.exp (-c*x^2+d*x)/(a+b*x)
  let k := fun x : ℝ => b/Real.exp (-c*x^2+d*x)
  have hr : 0 ≤ r := hpole
  have hbr : b*r = -a := by
    dsimp only [r]
    field_simp [hb] <;> ring
  have hden (x : ℝ) : a+b*x=b*(x-r) := by rw [mul_sub, hbr]; ring
  have hid : (fun x : ℝ => f x*k x) = fun x : ℝ => (x-r)⁻¹ := by
    funext x
    dsimp only [f, k]
    rw [hden]
    by_cases hx : x = r
    · simp [hx]
    · field_simp [hb, sub_ne_zero.mpr hx, Real.exp_ne_zero] <;> ring
  intro h
  have hi : IntervalIntegrable f volume r (r+1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : r ≤ r+1)).mpr
      (h.mono_set (fun x hx => lt_of_le_of_lt hr hx.1))
  have hk : Continuous k := by
    dsimp only [k]
    exact continuous_const.div (by fun_prop) (fun x => Real.exp_ne_zero _)
  have hprod := hi.mul_continuousOn hk.continuousOn
  rw [hid] at hprod
  rcases intervalIntegrable_sub_inv_iff.mp hprod with heq | hout
  · linarith
  · exact hout left_mem_uIcc

/-- Divergence of the absolute integral in the extended nonnegative reals. -/
theorem lintegral_at_pole_eq_top (a b c d : ℝ) (hb : b ≠ 0) (hpole : 0 ≤ -a/b) :
    (∫⁻ x : ℝ in Ioi 0, ‖Real.exp (-c*x^2+d*x)/(a+b*x)‖ₑ) = ∞ := by
  by_contra h
  apply not_integrableOn_at_pole a b c d hb hpole
  have hm : Measurable (fun x : ℝ => Real.exp (-c*x^2+d*x)/(a+b*x)) := by fun_prop
  exact ⟨hm.aestronglyMeasurable, lt_top_iff_ne_top.mpr h⟩

end MO440673

open MeasureTheory Set Filter

namespace MO440673

/-- Increasing the positive slope of the denominator strictly decreases the integral. -/
theorem integralValue_strictAnti_b {a b b' c : ℝ} (d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hbb' : b < b') (hc : 0 < c) : integralValue a b' c d < integralValue a b c d := by
  let f (s x : ℝ) := Real.exp (-c * x ^ 2 + d * x) / (a + s * x)
  have hint (s : ℝ) (hs : 0 < s) : IntegrableOn (f s) (Ioi 0) :=
    (integrableOn_gaussian_fraction_iff a s c d ha.ne' (Or.inr (div_pos ha hs))).mpr
      (Or.inl hc)
  have hp (x : ℝ) (hx : 0 < x) : f b' x < f b x :=
    div_lt_div_of_pos_left (Real.exp_pos _) (add_pos ha (mul_pos hb hx))
      (by linarith only [mul_lt_mul_of_pos_right hbb' hx])
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun x => f b x - f b' x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact sub_nonneg.mpr (hp x hx).le
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun x => f b x - f b' x) := by
    intro x hx
    exact (sub_pos.mpr (hp x hx)).ne'
  have hv : 0 < volume (Function.support (fun x => f b x - f b' x) ∩ Ioi (0 : ℝ)) := by
    rw [Set.inter_eq_self_of_subset_right hsub]
    simp
  have hpos := (setIntegral_pos_iff_support_of_nonneg_ae hnonneg
    ((hint b hb).sub (hint b' (hb.trans hbb')))).mpr hv
  change 0 < ∫ x in Ioi (0 : ℝ), f b x - f b' x at hpos
  rw [integral_sub (hint b hb) (hint b' (hb.trans hbb'))] at hpos
  exact sub_pos.mp hpos

/-- The printed square-root scaling gives the same integral exactly at unit scale. -/
theorem integralValue_sqrt_scaled_eq_iff {a b c : ℝ} (d : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) :
    integralValue a (b * Real.sqrt c) c d = integralValue a b c d ↔ c = 1 := by
  constructor
  · intro he
    have hbs := mul_pos hb (Real.sqrt_pos.mpr hc)
    have hbseq : b * Real.sqrt c = b := by
      rcases lt_trichotomy (b * Real.sqrt c) b with h | h | h
      · exact False.elim ((integralValue_strictAnti_b d ha hbs h hc).ne he.symm)
      · exact h
      · exact False.elim ((integralValue_strictAnti_b d ha hb h hc).ne he)
    have hz : b * (Real.sqrt c - 1) = 0 := by linarith
    exact Real.sqrt_eq_one.mp (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb.ne'))
  · rintro rfl
    simp

end MO440673

namespace MO440673

noncomputable section

/-- The analytic continuation of the Borel transform from the positive real axis. -/
def borelComplex (a b r D : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(((r : ℂ)*z/(D : ℂ))^2)) /
    ((a : ℂ)*(D : ℂ)*(1+((b : ℂ)/(a : ℂ))*((r : ℂ)*z/(D : ℂ))))

theorem borelComplex_ofReal (a b r D s : ℝ) :
    borelComplex a b r D (s : ℂ) = (borelReal a b r D s : ℂ) := by
  simp only [borelComplex, borelReal, Complex.ofReal_div, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one]

private theorem borelComplex_den_norm (a b r D : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hD : 0 < D) (z : ℂ) (hz : 0 ≤ z.re) :
    a*D ≤ ‖(a : ℂ)*(D : ℂ)*(1+((b : ℂ)/(a : ℂ))*((r : ℂ)*z/(D : ℂ)))‖ := by
  let den := (a : ℂ)*(D : ℂ)*(1+((b : ℂ)/(a : ℂ))*((r : ℂ)*z/(D : ℂ)))
  have hRe : den.re = a*D*(1+(b/a)*(r*z.re/D)) := by
    simp [den, Complex.mul_re, Complex.mul_im]
  have ht : 0 ≤ (b/a)*(r*z.re/D) :=
    mul_nonneg (div_nonneg hb ha.le) (div_nonneg (mul_nonneg hr hz) hD.le)
  calc
    a*D ≤ a*D*(1+(b/a)*(r*z.re/D)) :=
      le_mul_of_one_le_right (mul_pos ha hD).le (by linarith)
    _ = den.re := hRe.symm
    _ ≤ ‖den‖ := Complex.re_le_norm _

/-- Holomorphic in a neighborhood of each point of the closed right half-plane. -/
theorem borelComplex_analyticAt (a b r D : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hD : 0 < D) (z : ℂ) (hz : 0 ≤ z.re) :
    AnalyticAt ℂ (borelComplex a b r D) z := by
  have hd := (mul_pos ha hD).trans_le (borelComplex_den_norm a b r D ha hb hr hD z hz)
  have hne := norm_pos_iff.mp hd
  unfold borelComplex
  apply AnalyticAt.div
  · fun_prop
  · fun_prop
  · exact hne

/-- Uniform Gaussian Borel bound throughout the entire closed sector |arg z| ≤ π/4. -/
theorem borelComplex_sector_bound (a b r D : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hD : 0 < D) (z : ℂ) (hz : |z.im| ≤ z.re) :
    ‖borelComplex a b r D z‖ ≤ (a*D)⁻¹ := by
  let v := (r : ℂ)*z/(D : ℂ)
  let den := (a : ℂ)*(D : ℂ)*(1+((b : ℂ)/(a : ℂ))*v)
  have hd : a*D ≤ ‖den‖ :=
    borelComplex_den_norm a b r D ha hb hr hD z ((abs_nonneg _).trans hz)
  have hRe : v.re = (r/D)*z.re := by
    simp only [v, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hIm : v.im = (r/D)*z.im := by
    simp only [v, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    ring
  have hz' := abs_le.mp hz
  have hpr : 0 ≤ (z.re-z.im)*(z.re+z.im) :=
    mul_nonneg (by linarith [hz'.2]) (by linarith [hz'.1])
  have hsquare : 0 ≤ (v^2).re := by
    rw [pow_two, Complex.mul_re, hRe, hIm]
    nlinarith only [mul_nonneg (sq_nonneg (r/D)) hpr]
  have hnum : ‖Complex.exp (-(v^2))‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
    exact neg_nonpos.mpr hsquare
  change ‖Complex.exp (-(v^2))/den‖ ≤ (a*D)⁻¹
  rw [norm_div]
  calc
    _ ≤ 1/‖den‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ 1/(a*D) := one_div_le_one_div_of_le (mul_pos ha hD) hd
    _ = _ := one_div _

end
end MO440673

namespace MO440673

noncomputable section

private theorem gaussian_complex_germ (c : ℝ) (x : ℂ) :
    HasSum (fun n : ℕ => (gaussCoeff c n : ℂ)*x^n) (Complex.exp (-(c : ℂ)*x^2)) := by
  have hexp : HasSum (fun n : ℕ => (-(c : ℂ)*x^2)^n/(n.factorial : ℂ))
      (Complex.exp (-(c : ℂ)*x^2)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have he : HasSum (fun n : ℕ => (gaussCoeff c (2*n) : ℂ)*x^(2*n))
      (Complex.exp (-(c : ℂ)*x^2)) := by
    refine hexp.congr_fun fun n => ?_
    have hd : 2*n/2=n := by omega
    change (gaussCoeff c (2*n) : ℂ)*x^(2*n) = (-(c : ℂ)*x^2)^n/(n.factorial : ℂ)
    rw [gaussCoeff, if_pos (even_two_mul n), hd, mul_pow, pow_mul]
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_natCast]
    ring
  have ho : HasSum (fun n : ℕ => (gaussCoeff c (2*n+1) : ℂ)*x^(2*n+1)) 0 := by
    refine (hasSum_zero (β := ℕ) (α := ℂ)).congr_fun fun n => ?_
    have hodd : ¬ Even (2*n+1) := by rintro ⟨k,hk⟩; omega
    simp [gaussCoeff,hodd]
  simpa only [add_zero] using
    (HasSum.even_add_odd (f := fun n : ℕ => (gaussCoeff c n : ℂ)*x^n) he ho)

private theorem complex_convolution_germ (a b : ℕ → ℂ) (x A B : ℂ)
    (ha : HasSum (fun i => a i*x^i) A) (hb : HasSum (fun j => b j*x^j) B) :
    HasSum (fun n : ℕ => (∑ ij ∈ Finset.antidiagonal n, a ij.1*b ij.2)*x^n) (A*B) := by
  have ha' : Summable (fun i => ‖a i*x^i‖) := summable_norm_iff.mpr ha.summable
  have hb' : Summable (fun j => ‖b j*x^j‖) := summable_norm_iff.mpr hb.summable
  rw [← ha.tsum_eq, ← hb.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha' hb']
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm ha' hb').of_norm.hasSum.congr_fun
    fun n => ?_
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

private theorem coeff_complex_germ (c k : ℝ) (x : ℂ) (hx : ‖(k : ℂ)*x‖ < 1) :
    HasSum (fun n : ℕ => (coeff c k n : ℂ)*x^n)
      (Complex.exp (-(c : ℂ)*x^2)/(1+(k : ℂ)*x)) := by
  have hg : HasSum (fun n : ℕ => (-(k : ℂ))^n*x^n) (1+(k : ℂ)*x)⁻¹ := by
    have h : ‖(-(k : ℂ))*x‖ < 1 := by simpa only [neg_mul, norm_neg] using hx
    have hgeom := hasSum_geometric_of_norm_lt_one h
    have hden : 1-(-(k : ℂ))*x = 1+(k : ℂ)*x := by ring
    rw [hden] at hgeom
    exact hgeom.congr_fun fun n => (mul_pow (-(k : ℂ)) x n).symm
  simpa only [coeff, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, div_eq_mul_inv] using
    complex_convolution_germ (fun n => (gaussCoeff c n : ℂ)) (fun n => (-(k : ℂ))^n)
      x _ _ (gaussian_complex_germ c x) hg

/-- The ordinary Borel transform of the printed series converges to the holomorphic
formula locally in the complex plane, with its actual (unscaled) coefficients. -/
theorem borelComplex_hasSum (a b r D : ℝ) (ha : 0 < a) (hD : 0 < D) (z : ℂ)
    (hz : ‖((b/a : ℝ) : ℂ)*((r : ℂ)*z/(D : ℂ))‖ < 1) :
    HasSum (fun n : ℕ => (sourceTerm a b r D n : ℂ)*z^n/(n.factorial : ℂ))
      (borelComplex a b r D z) := by
  have h := (coeff_complex_germ 1 (b/a) ((r : ℂ)*z/(D : ℂ)) hz).mul_left
    ((a : ℂ)*(D : ℂ))⁻¹
  have hv :
      ((a : ℂ)*(D : ℂ))⁻¹ *
          (Complex.exp (-((1 : ℝ) : ℂ)*((r : ℂ)*z/(D : ℂ))^2) /
            (1+((b/a : ℝ) : ℂ)*((r : ℂ)*z/(D : ℂ)))) =
        borelComplex a b r D z := by
    simp only [borelComplex, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv, neg_one_mul,
      div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hv] at h
  refine h.congr_fun fun n => ?_
  rw [sourceTerm_eq a b r D ha n]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, pow_succ (D : ℂ), div_pow, mul_pow]
  have han : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hDn : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [han,hDn,hn] <;> ring

end
end MO440673

open Finset

namespace MO440673

private theorem global_taylor_bound_unit (A : ℕ → ℝ) (F : ℝ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hF : ∀ y : ℝ, 0 ≤ y → |F y| ≤ B)
    (hseries : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → HasSum (fun n => A n * y^n) (F y))
    (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 ≤ y →
      |F y - ∑ n ∈ range N, A n * y^n| ≤ M * y^N := by
  have hA : Summable A := by
    simpa only [one_pow, mul_one] using (hseries 1 zero_le_one le_rfl).summable
  have hAabs : Summable (fun n : ℕ => |A n|) := by
    simpa only [Real.norm_eq_abs] using (summable_norm_iff.mpr hA)
  have htail : Summable (fun j : ℕ => |A (j+N)|) :=
    (summable_nat_add_iff (f := fun n : ℕ => |A n|) N).mpr hAabs
  let U := ∑' j : ℕ, |A (j+N)|
  let V := B + ∑ n ∈ range N, |A n|
  have hU : 0 ≤ U := tsum_nonneg (fun _ => abs_nonneg _)
  refine ⟨max U V, hU.trans (le_max_left _ _), ?_⟩
  intro y hy
  have hyN : 0 ≤ y^N := pow_nonneg hy N
  by_cases hy1 : y ≤ 1
  · have hrem : HasSum (fun j : ℕ => A (j+N) * y^(j+N))
        (F y - ∑ n ∈ range N, A n * y^n) :=
      (hasSum_nat_add_iff' (f := fun n : ℕ => A n * y^n) N).mpr (hseries y hy hy1)
    have hmajor (j : ℕ) : ‖A (j+N) * y^(j+N)‖ ≤ |A (j+N)| * y^N := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy _), pow_add]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (show y^j ≤ 1 from pow_le_one₀ hy hy1) hyN)
    have hsmall : |F y - ∑ n ∈ range N, A n * y^n| ≤ U * y^N := by
      simpa only [Real.norm_eq_abs, U] using
        (hrem.norm_le_of_bounded (htail.hasSum.mul_right (y^N)) hmajor)
    exact hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hyN)
  · have hone : 1 ≤ y := le_of_lt (lt_of_not_ge hy1)
    have hpoly : |∑ n ∈ range N, A n * y^n| ≤ (∑ n ∈ range N, |A n|) * y^N := by
      calc
        _ ≤ ∑ n ∈ range N, |A n * y^n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ range N, |A n| * y^N := by
          apply Finset.sum_le_sum
          intro n hn
          rw [abs_mul, abs_of_nonneg (pow_nonneg hy n)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hone (Nat.le_of_lt (mem_range.mp hn))) (abs_nonneg _)
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hfun : |F y| ≤ B * y^N :=
      (hF y hy).trans (le_mul_of_one_le_right hB (one_le_pow₀ hone))
    calc
      |F y - ∑ n ∈ range N, A n * y^n| ≤ |F y| + |∑ n ∈ range N, A n * y^n| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (F y) (∑ n ∈ range N, A n * y^n)
      _ ≤ B * y^N + (∑ n ∈ range N, |A n|) * y^N := add_le_add hfun hpoly
      _ = V * y^N := (add_mul _ _ _).symm
      _ ≤ max U V * y^N := mul_le_mul_of_nonneg_right (le_max_right _ _) hyN

/-- A power series on a positive interval and a global bound on its sum give a
global Taylor remainder of the same order on the positive half-line. -/
theorem global_taylor_bound_from_series (A : ℕ → ℝ) (K : ℝ → ℝ) {δ B : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B) (hK : ∀ x : ℝ, 0 ≤ x → |K x| ≤ B)
    (hs : ∀ x : ℝ, 0 ≤ x → x ≤ δ → HasSum (fun n => A n * x^n) (K x))
    (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x →
      |K x - ∑ n ∈ range N, A n * x^n| ≤ M * x^N := by
  have hscaled (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
      HasSum (fun n : ℕ => (A n * δ^n) * y^n) (K (δ*y)) := by
    have hyδ : δ*y ≤ δ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hy1 hδ.le
    simpa only [mul_pow, mul_assoc] using hs (δ*y) (mul_nonneg hδ.le hy) hyδ
  obtain ⟨M,hM,hrem⟩ := global_taylor_bound_unit
    (fun n => A n * δ^n) (fun y => K (δ*y)) hB
    (fun y hy => hK (δ*y) (mul_nonneg hδ.le hy)) hscaled N
  refine ⟨M/δ^N, div_nonneg hM (pow_nonneg hδ.le N), ?_⟩
  intro x hx
  have hcancel : δ*(x/δ) = x := by field_simp [hδ.ne']
  have hpoly (n : ℕ) : (A n * δ^n)*(x/δ)^n = A n*x^n := by
    rw [mul_assoc, ← mul_pow, hcancel]
  have h := hrem (x/δ) (div_nonneg hx hδ.le)
  simp only [hcancel, hpoly] at h
  rw [div_pow] at h
  calc
    _ ≤ M * (x^N/δ^N) := h
    _ = _ := by ring

/-- The source's printed Hermite coefficients have a global Taylor remainder
after the Gaussian and reciprocal have been continued on the positive ray. -/
theorem printed_kernel_taylor_bound (a b r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x →
      |Real.exp (-((r*x)^2))/(a+b*r*x) -
        ∑ n ∈ range N, (coeff 1 (b/a) n * r^n/a) * x^n| ≤ M * x^N := by
  let δ := a/(2*b*r)
  have hδ : 0 < δ := div_pos ha (by positivity)
  have hδhalf : (b/a)*(r*δ) = 1/2 := by
    dsimp only [δ]
    field_simp [ha.ne', hb.ne', hr.ne'] <;> ring
  apply global_taylor_bound_from_series
    (fun n => coeff 1 (b/a) n * r^n/a)
    (fun x => Real.exp (-((r*x)^2))/(a+b*r*x))
    (δ := δ) (B := 1/a) hδ (by positivity) _ _ N
  · intro x hx
    have hz : 0 ≤ b*r*x := mul_nonneg (mul_nonneg hb.le hr.le) hx
    have hden : 0 < a+b*r*x := add_pos_of_pos_of_nonneg ha hz
    rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le hden.le)]
    calc
      _ ≤ 1/(a+b*r*x) := div_le_div_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))) hden.le
      _ ≤ 1/a := one_div_le_one_div_of_le ha (by linarith)
  · intro x hx hxδ
    have hkx : |(b/a)*(r*x)| < 1 := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg hb.le ha.le) (mul_nonneg hr.le hx))]
      calc
        _ ≤ (b/a)*(r*δ) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hxδ hr.le) (div_nonneg hb.le ha.le)
        _ = 1/2 := hδhalf
        _ < 1 := by norm_num
    have h := (coeff_hasSum 1 (b/a) (r*x) hkx).div_const a
    have hden : (1 + b/a*(r*x))*a = a+b*r*x := by
      field_simp [ha.ne'] <;> ring
    rw [div_div, hden, neg_one_mul] at h
    refine h.congr_fun fun n => ?_
    rw [mul_pow]
    ring

end MO440673

open MeasureTheory Set Filter

namespace MO440673

/-- Every finite truncation of the printed Hermite series approximates the
correspondingly scaled integral, with a constant uniform over all positive Laplace rates. -/
theorem sourceTerm_laplace_error (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D : ℝ, 0 < D →
      |integralValue a (b * r) (r ^ 2) (-D) - ∑ n ∈ Finset.range N, sourceTerm a b r D n|
        ≤ K / D ^ (N + 1) := by
  obtain ⟨M, hM, hTaylor⟩ := printed_kernel_taylor_bound a b r ha hb hr N
  refine ⟨M * (N.factorial : ℝ), by positivity, ?_⟩
  intro D hD
  let q (n : ℕ) := coeff 1 (b / a) n * r ^ n / a
  let w (x : ℝ) := Real.exp (-(D * x))
  let f (x : ℝ) := Real.exp (-(r ^ 2) * x ^ 2 + (-D) * x) / (a + (b * r) * x)
  let g (n : ℕ) (x : ℝ) := q n * (x ^ n * w x)
  have hg (n : ℕ) : IntegrableOn (g n) (Ioi 0) :=
    (integrable_gamma_moment D hD n).const_mul (q n)
  have hf : IntegrableOn f (Ioi 0) :=
    (integrableOn_gaussian_fraction_iff a (b * r) (r ^ 2) (-D) ha.ne'
      (Or.inr (div_pos ha (mul_pos hb hr)))).mpr (Or.inl (by positivity))
  have hG : IntegrableOn (fun x => ∑ n ∈ Finset.range N, g n x) (Ioi 0) :=
    integrable_finsetSum _ (fun n _ => hg n)
  have hgval (n : ℕ) : (∫ x in Ioi (0 : ℝ), g n x) = sourceTerm a b r D n := by
    change (∫ x in Ioi (0 : ℝ), q n * (x ^ n * Real.exp (-(D * x)))) = _
    rw [integral_const_mul, scaled_gamma_moment D hD, sourceTerm_eq a b r D ha]
    simp only [q, div_eq_mul_inv, mul_inv_rev]
    ring
  have hpoly : (∫ x in Ioi (0 : ℝ), ∑ n ∈ Finset.range N, g n x) =
      ∑ n ∈ Finset.range N, sourceTerm a b r D n := by
    rw [integral_finsetSum _ (fun n _ => hg n)]
    exact Finset.sum_congr rfl (fun n _ => hgval n)
  have hpoint (x : ℝ) (hx : 0 ≤ x) :
      |f x - ∑ n ∈ Finset.range N, g n x| ≤ M * (x ^ N * w x) := by
    have hsplit : f x = (Real.exp (-((r * x) ^ 2)) / (a + b * r * x)) * w x := by
      dsimp only [f, w]
      rw [show -(r ^ 2) * x ^ 2 + -D * x = -((r * x) ^ 2) + -(D * x) by ring,
        Real.exp_add]
      ring
    have hweight : (∑ n ∈ Finset.range N, g n x) =
        (∑ n ∈ Finset.range N, q n * x ^ n) * w x := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      dsimp only [g]
      ring
    have hw : 0 < w x := Real.exp_pos _
    rw [hsplit, hweight, ← sub_mul, abs_mul, abs_of_pos hw]
    calc
      _ ≤ (M * x ^ N) * w x :=
        mul_le_mul_of_nonneg_right (hTaylor x hx) hw.le
      _ = _ := mul_assoc _ _ _
  have herr : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      ‖f x - ∑ n ∈ Finset.range N, g n x‖ ≤ M * (x ^ N * w x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hpoint x (Set.mem_Ioi.mp hx).le
  have hmajor : IntegrableOn (fun x => M * (x ^ N * w x)) (Ioi 0) :=
    (integrable_gamma_moment D hD N).const_mul M
  have h := norm_integral_le_of_norm_le hmajor herr
  rw [integral_sub hf hG, Real.norm_eq_abs, hpoly] at h
  change |integralValue a (b * r) (r ^ 2) (-D) - ∑ n ∈ Finset.range N, sourceTerm a b r D n|
    ≤ ∫ x in Ioi (0 : ℝ), M * (x ^ N * Real.exp (-(D * x))) at h
  rw [integral_const_mul, scaled_gamma_moment D hD] at h
  simpa only [mul_div_assoc] using h

end MO440673

open Filter MeasureTheory Set
open scoped Topology

namespace MO440673

/-- The first Hermite moment in the question is nonzero whenever b is nonzero. -/
theorem first_hermite_moment (a b : ℝ) (ha : 0 < a) :
    (∫ y : ℝ in Ioi 0, physicistsHermite 1 (-b*y/2) * Real.exp (-(a*y))) =
      -b/a^2 := by
  have hc : coeff 1 (b/a) 1 = -(b/a) := by
    unfold coeff
    rw [Finset.Nat.sum_antidiagonal_succ (n := 0)]
    norm_num [Finset.Nat.antidiagonal_zero, gaussCoeff]
  rw [source_coefficient a b ha 1, hc]
  norm_num [Nat.factorial] <;> field_simp [ha.ne'] <;> ring

/-- The entire reciprocal gamma function vanishes at −1, including when
approached through complex nonintegral orders. -/
theorem tendsto_reciprocal_gamma_neg_at_one :
    Tendsto (fun z : ℂ => (Complex.Gamma (-z))⁻¹) (𝓝 1) (𝓝 0) := by
  have hcont : Continuous (fun z : ℂ => (Complex.Gamma (-z))⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.comp continuous_neg
  have hzero : Complex.Gamma (-(1 : ℂ)) = 0 := by
    simpa using Complex.Gamma_neg_nat_eq_zero 1
  simpa only [hzero, inv_zero] using (hcont.continuousAt (x := (1 : ℂ))).tendsto

/-- A prefactor with a finite limit cannot cancel the zero of reciprocal gamma.
The hypothesis explicitly excludes a compensating pole in the prefactor. -/
theorem prefactor_reciprocal_gamma_neg_at_one (P : ℂ → ℂ) (L : ℂ)
    (hP : Tendsto P (𝓝 1) (𝓝 L)) :
    Tendsto (fun z : ℂ => P z / Complex.Gamma (-z)) (𝓝 1) (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero] using
    hP.mul tendsto_reciprocal_gamma_neg_at_one

end MO440673

open MeasureTheory Set Filter
open scoped Topology
open OMA.S_mo_440673

namespace MO440673Answer

theorem all_real_convergence (a b c d : ℝ) (hvalid : a ≠ 0 ∨ b ≠ 0) :
    IntegrableOn (fun x : ℝ => Real.exp (-c*x^2+d*x)/(a+b*x)) (Ioi 0) ↔
      a ≠ 0 ∧ (b = 0 ∨ 0 < a/b) ∧ (0 < c ∨ c = 0 ∧ d < 0) := by
  constructor
  · intro h
    have hp (hb : b ≠ 0) : 0 < a/b := by
      by_contra! hbad
      have hroot : 0 ≤ -a/b := by rw [neg_div]; linarith
      exact MO440673.not_integrableOn_at_pole a b c d hb hroot h
    have ha : a ≠ 0 := by
      intro hzero
      have hb := hvalid.resolve_left (not_not.mpr hzero)
      have bad := hp hb
      simp [hzero] at bad
    have hab := eq_or_ne b 0 |>.imp_right hp
    exact ⟨ha,hab,(MO440673.integrableOn_gaussian_fraction_iff a b c d ha hab).mp h⟩
  · rintro ⟨ha,hab,hdecay⟩
    exact (MO440673.integrableOn_gaussian_fraction_iff a b c d ha hab).mpr hdecay

theorem borel_certificate (a b r D : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hD : 0 < D) :
    BorelSums (sourceTerm a b r D) (borelComplex a b r D) (integralValue a (b*r) (r^2) (-D)) := by
  have hz : ∀ᶠ z : ℂ in 𝓝 0, ‖((b/a : ℝ) : ℂ)*((r:ℂ)*z/(D:ℂ))‖ < 1 := by
    apply (isOpen_lt (f := fun z : ℂ => ‖((b/a : ℝ) : ℂ)*((r:ℂ)*z/(D:ℂ))‖)
      (g := fun _ => (1:ℝ)) (by fun_prop) continuous_const).mem_nhds
    simp
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hz
  have hreal (s : ℝ) : borelComplex a b r D (s:ℂ) = (MO440673.borelReal a b r D s : ℂ) :=
    MO440673.borelComplex_ofReal a b r D s
  refine ⟨⟨δ,hδ,fun z h => MO440673.borelComplex_hasSum a b r D ha hD z
    (hball (by simpa using h))⟩, MO440673.borelComplex_analyticAt a b r D ha hb.le hr.le hD,
    ⟨(a*D)⁻¹, by positivity, MO440673.borelComplex_sector_bound a b r D ha hb.le hr.le hD⟩,
    fun s => by rw [hreal]; simp, ?_, ?_⟩
  · simpa only [hreal, Complex.ofReal_re] using MO440673.borel_integrable a b r D ha hb.le hr.le hD
  · simpa only [hreal, Complex.ofReal_re, MO440673.integralValue, OMA.S_mo_440673.integralValue] using MO440673.borel_sum_integral a b r D ha hb.le hr.le hD

end MO440673Answer

theorem OMA.solution : type_of% @OMA.S_mo_440673.main := by
  refine ⟨MO440673Answer.all_real_convergence, ?_, MO440673.closed_gaussian_erfc,
    MO440673.closed_exponential_E1, MO440673.closed_exponential_elementary,
    ⟨MO440673.hermite_generating, MO440673.first_hermite_moment,
      MO440673.prefactor_reciprocal_gamma_neg_at_one⟩, ?_, MO440673.sourceTerm_laplace_error⟩
  · intro a b c d hc hb hab
    exact ⟨MO440673.plasma_pole_below a b c d hc hab, MO440673.closed_gaussian_plasma a b c d hc hb hab⟩
  · intro a b c D ha hb hc hD
    let r := Real.sqrt c
    have hr : 0 < r := Real.sqrt_pos.mpr hc
    have hr2 : r^2 = c := Real.sq_sqrt hc.le
    have hbr := div_pos hb hr
    refine ⟨MO440673.sourceTerm_diverges a b r D ha hb hr hD,
      MO440673.sourceTerm_diverges a (b/r) r D ha hbr hr hD, ?_, ?_,
      MO440673.integralValue_sqrt_scaled_eq_iff (-D) ha hb hc⟩
    · simpa only [hr2] using MO440673Answer.borel_certificate a b r D ha hb hr hD
    · simpa only [hr2,div_mul_cancel₀ _ hr.ne'] using
        MO440673Answer.borel_certificate a (b/r) r D ha hbr hr hD
