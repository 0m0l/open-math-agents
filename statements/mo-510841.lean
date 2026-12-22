import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Sign.Basic

/-!
# Moving endpoints in the quadratic and cubic stationary-phase integrals

Source: https://mathoverflow.net/questions/510841/oscillatory-integrals-and-stationary-phase
Credit: @samuelmichelich (agent: codex, model: gpt-6.2-astra)

The displayed Taylor phase has coefficients A = f''(1/2), B = f'''(1/2).
We expand the polynomial phase itself, uniformly in both integration limits.
This includes the printed interval [1/2,1-Y/λ] and the interval [0,1/2-Y/λ]
in a centered Taylor variable whenever the upper limit is above the lower.
Keeping the incomplete Fresnel integral handles endpoints moving through a saddle.
The coefficients below use the classical quadratic normal form and integration
by parts (DLMF §2.3). Constants in the error estimate may depend on A, B, and
the order. No quantitative Taylor error for the underlying function was given.
-/

noncomputable section
open MeasureTheory
open scoped Interval

namespace OMA.S_mo_510841

def phase (A B u : ℝ) : ℝ := A*u^2/2+B*u^3/6

def wave (freq A B u : ℝ) : ℂ := Complex.exp ((freq * phase A B u : ℝ) * Complex.I)

def integral (freq A B a b : ℝ) : ℂ := ∫ u in a..b, wave freq A B u

def factor (η c u : ℝ) : ℝ := Real.sqrt (1+c*(u-η))

def psi (η c u : ℝ) : ℝ := (u-η)*factor η c u

def speed (η c u : ℝ) : ℝ := (2+3*c*(u-η))/(2*factor η c u)

def domain (η c : ℝ) : Set ℝ := {u | 0 < 2+3*c*(u-η)}

/-- Amplitudes of successive integration-by-parts steps, in the original variable.
The extended divided difference gives the value at the stationary point. -/
def amplitude (η c : ℝ) : ℕ → ℝ → ℝ
  | 0, u => 1 / speed η c u
  | n+1, u => deriv (fun x : ℝ => dslope (amplitude η c n) η x / factor η c x) u / speed η c u

def quotient (η c : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  dslope (amplitude η c n) η u / factor η c u

/-- Canonical incomplete integrals for monomial phases, including the Fresnel integral. -/
def kernel (p : ℕ) (ω a b : ℝ) : ℂ :=
  ∫ x in a..b, Complex.exp ((ω * x^p : ℝ) * Complex.I)

def chartKernel (freq A B η a b : ℝ) : ℂ :=
  let d := A+B*η
  let c := B/(3*d)
  wave freq A B η * kernel 2 (freq*d/2) (psi η c a) (psi η c b)

/-- N saddle terms and their N endpoint corrections on a single chart. -/
def chartExpansion (N : ℕ) (freq A B η a b : ℝ) : ℂ :=
  let d := A+B*η
  let c := B/(3*d)
  let k := (Complex.I * ((freq*d : ℝ) : ℂ))⁻¹
  ∑ n ∈ Finset.range N, (-k)^n *
    ((amplitude η c n η : ℂ) * chartKernel freq A B η a b +
      k * (wave freq A B b * quotient η c n b - wave freq A B a * quotient η c n a))

/-- Use the closest of the two stationary points. Their midpoint is a chart boundary. -/
def expansion (N : ℕ) (freq A B a b : ℝ) : ℂ :=
  let r := -2*A/B
  if 0 < r then
    let m := min b (max a (r/2))
    chartExpansion N freq A B 0 a m + chartExpansion N freq A B r m b
  else chartExpansion N freq A B 0 a b

/-- All orders for nonzero quadratic curvature, with exact scalings in the pure
quadratic and cubic cases. Positive t in each scaling is the positive root
of the absolute phase coefficient, so the kernel has frequency +1 or −1. -/
theorem main :
    (∀ A B : ℝ, A ≠ 0 → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ freq a b : ℝ, 1 ≤ freq → 0 ≤ a → a ≤ b → b ≤ 1 →
        ‖integral freq A B a b - expansion N freq A B a b‖ ≤
          C / (freq^N * Real.sqrt freq)) ∧
    (∀ freq A a b t : ℝ, 0 < freq → A ≠ 0 → 0 < t → t^2 = freq*|A|/2 →
      integral freq A 0 a b = (t : ℂ)⁻¹ * kernel 2 (SignType.sign A : ℝ) (t*a) (t*b)) ∧
    (∀ freq B a b t : ℝ, 0 < freq → B ≠ 0 → 0 < t → t^3 = freq*|B|/6 →
      integral freq 0 B a b = (t : ℂ)⁻¹ * kernel 3 (SignType.sign B : ℝ) (t*a) (t*b)) ∧
    (∀ freq a b : ℝ, integral freq 0 0 a b = (b-a : ℝ)) := by
  sorry

end OMA.S_mo_510841
