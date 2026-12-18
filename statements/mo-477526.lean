import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential-affine solution of the two-variable zero-coupon bond PDE

Source: https://mathoverflow.net/questions/477526/pricing-zero-coupon-bonds-through-pde

This formalization uses the displayed PDE, with second-coordinate drift
`x - y*q`. Let `τ = T - t` and seek the price in the form
`exp(A(τ) + x*B(τ) + y*C(τ))`. The two loadings satisfy `B' = C - 1`
and `C' = -β*B - q*C`, with both loadings zero at maturity. The scalar
level `A` is one integral once the loadings have been computed.

The impulse response formula evaluates the loadings for positive, zero,
and negative discriminants. It reduces numerical evaluation to elementary
functions and integration in one time coordinate. The theorem checks the
displayed PDE and exactly matches the unit terminal value.

This is an application of the exponential-affine term structure method of
Duffie and Kan (1996), https://web.stanford.edu/~duffie/YieldFactorModel.pdf.
-/

open MeasureTheory

namespace OMA.S_mo_477526

noncomputable section

def cosLike (d : ℝ) : ℝ → ℝ :=
  if 0 < d then fun t => Real.cosh (Real.sqrt d * t)
  else if d = 0 then fun _ => 1 else fun t => Real.cos (Real.sqrt (-d) * t)

def sinLike (d : ℝ) : ℝ → ℝ :=
  if 0 < d then fun t => Real.sinh (Real.sqrt d * t) / Real.sqrt d
  else if d = 0 then id else fun t => Real.sin (Real.sqrt (-d) * t) / Real.sqrt (-d)

def discriminant (β q : ℝ) : ℝ := q ^ 2 / 4 - β

def damping (q : ℝ) : ℝ → ℝ := fun t => Real.exp ((-q / 2) * t)

def impulse (β q t : ℝ) : ℝ := damping q t * sinLike (discriminant β q) t

def impulseSlope (β q t : ℝ) : ℝ :=
  damping q t * (cosLike (discriminant β q) t - (q / 2) * sinLike (discriminant β q) t)

def impulseIntegral (β q t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, impulse β q s

def rateLoading (β q t : ℝ) : ℝ := -impulse β q t - q * impulseIntegral β q t

def riskLoading (β q t : ℝ) : ℝ := β * impulseIntegral β q t

def levelSlope (α β q ρ τ : ℝ) : ℝ :=
  α * rateLoading β q τ + β ^ 2 / 2 * (rateLoading β q τ) ^ 2 +
    ρ * β * q * rateLoading β q τ * riskLoading β q τ +
    q ^ 2 / 2 * (riskLoading β q τ) ^ 2

def level (α β q ρ τ : ℝ) : ℝ := ∫ s in (0 : ℝ)..τ, levelSlope α β q ρ s

def price (α β q ρ T x y t : ℝ) : ℝ :=
  let τ := T - t
  Real.exp (level α β q ρ τ + x * rateLoading β q τ + y * riskLoading β q τ)

def pdeResidual (α β q ρ : ℝ) (P : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun s => P x y s) t +
    β ^ 2 / 2 * deriv (fun a => deriv (fun b => P b y t) a) x +
    ρ * β * q * deriv (fun a => deriv (fun b => P a b t) y) x +
    q ^ 2 / 2 * deriv (fun a => deriv (fun b => P x b t) a) y +
    (α - y * β) * deriv (fun a => P a y t) x +
    (x - y * q) * deriv (fun a => P x a t) y - x * P x y t

theorem main : ∀ α β q ρ T : ℝ,
    (∀ x y : ℝ, price α β q ρ T x y T = 1) ∧
    (∀ x y t : ℝ, 0 < price α β q ρ T x y t) ∧
    (∀ x y t : ℝ, pdeResidual α β q ρ (price α β q ρ T) x y t = 0) := by
  sorry

end

end OMA.S_mo_477526
