import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# A Gaussian integral with a linear denominator and its Hermite series

Source: https://mathoverflow.net/questions/440673
Credit: @samuelmichelich
Agent: codex
Model: gpt-6.2-astra

The question asks for the integral in its body, with exponent −c x²+d x,
and asks whether the displayed series in Hermite order can be summed. The
ordinary integral is taken on the real half-line. The convergence and named
function formulas below treat all real parameters for which the denominator
is not identically zero. No principal-value convention is imposed.

In the range a,b,c>0 and d=−D<0, the integrations in an individual
Hermite term exist. The physicists' polynomials are characterized by
exp(2zx−x²). With r=√c the posted argument −by/2 produces the cross term
−brxy. To obtain −bxy one uses −by/(2r). Both ordinary series diverge.
The explicit Borel transforms and a uniform large-D remainder bound
specify the summation and asymptotic senses in which the expansion is valid.

The real pole-free incomplete plasma dispersion function follows Baalrud,
"The incomplete plasma dispersion function", equations (1) and (4),
https://arxiv.org/abs/1301.0943 . The complementary error function and
exponential integral use the normalizations of DLMF 7.2.2 and 6.2.1.
The source's final computer-algebra expression contains Gamma(−n) in its
denominator. At n=1 reciprocal Gamma vanishes, whereas the actual first
Hermite moment is −b/a². We use the integral defining each Hermite term.
The separate series in powers of d in MathOverflow answer 462597 uses
a different expansion parameter.
-/

namespace OMA.S_mo_440673
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

def integralValue (a b c d : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, Real.exp (-c*x^2+d*x)/(a+b*x)

def incompletePlasma (ν w : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * ∫ u : ℝ in Ioi ν, Real.exp (-(u^2))/(u-w)

def erfcReal (ν : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ u : ℝ in Ioi ν, Real.exp (-(u^2))

def expIntegralE1 (L : ℝ) : ℝ := ∫ u : ℝ in Ioi L, Real.exp (-u)/u

def gaussCoeff (c : ℝ) (j : ℕ) : ℝ :=
  if Even j then (-c) ^ (j / 2) / (j / 2).factorial else 0

def hermiteCoeff (c b y : ℝ) (n : ℕ) : ℝ :=
  ∑ ij ∈ Finset.antidiagonal n, gaussCoeff c ij.1 * (-b*y)^ij.2 / ij.2.factorial

def physicistsHermite (n : ℕ) (z : ℝ) : ℝ := n.factorial * hermiteCoeff 1 (-2*z) 1 n

/-- D=−d is the Laplace rate. At r=√c this is the source's displayed nth term. -/
def sourceTerm (a b r D : ℝ) (n : ℕ) : ℝ :=
  r^n / D^(n+1) * ∫ y : ℝ in Ioi 0, physicistsHermite n (-b*y/2) * Real.exp (-(a*y))

def borelComplex (a b r D : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(((r : ℂ)*z/(D : ℂ))^2)) /
    ((a : ℂ)*(D : ℂ)*(1+((b : ℂ)/(a : ℂ))*((r : ℂ)*z/(D : ℂ))))

/-- The factorially normalized Taylor series has the stated analytic continuation,
bounded throughout the sector of semi-angle π/4. Its positive Laplace integral at
unit scale gives I. The factorial normalization here applies to the actual terms. -/
def BorelSums (A : ℕ → ℝ) (B : ℂ → ℂ) (I : ℝ) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ →
    HasSum (fun n : ℕ => (A n : ℂ) * z^n / (n.factorial : ℂ)) (B z)) ∧
  (∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ B z) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, |z.im| ≤ z.re → ‖B z‖ ≤ M) ∧
  (∀ s : ℝ, (B (s : ℂ)).im = 0) ∧
  IntegrableOn (fun s : ℝ => Real.exp (-s)*(B (s : ℂ)).re) (Ioi 0) ∧
  (∫ s : ℝ in Ioi 0, Real.exp (-s)*(B (s : ℂ)).re) = I

theorem main :
    (∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      (IntegrableOn (fun x : ℝ => Real.exp (-c*x^2+d*x)/(a+b*x)) (Ioi 0) ↔
       a ≠ 0 ∧ (b = 0 ∨ 0 < a/b) ∧ (0 < c ∨ c = 0 ∧ d < 0))) ∧
    (∀ a b c d : ℝ, 0 < c → b ≠ 0 → 0 < a/b →
      let ν := -d/(2*Real.sqrt c)
      let w := ν-a*Real.sqrt c/b
      w < ν ∧ integralValue a b c d =
        Real.sqrt Real.pi * Real.exp (d^2/(4*c))/b * incompletePlasma ν w) ∧
    (∀ a c d : ℝ, 0 < c → a ≠ 0 → integralValue a 0 c d =
        Real.sqrt Real.pi * Real.exp (d^2/(4*c))/(2*a*Real.sqrt c) *
        erfcReal (-d/(2*Real.sqrt c))) ∧
    (∀ a b d : ℝ, d < 0 → b ≠ 0 → 0 < a/b → integralValue a b 0 d =
        Real.exp ((-d)*(a/b))/b * expIntegralE1 ((-d)*(a/b))) ∧
    (∀ a d : ℝ, d < 0 → a ≠ 0 → integralValue a 0 0 d = -1/(a*d)) ∧
    ((∀ z x : ℝ, HasSum (fun n : ℕ => physicistsHermite n z * x^n / n.factorial)
        (Real.exp (2*z*x-x^2))) ∧
     (∀ a b : ℝ, 0 < a →
        (∫ y : ℝ in Ioi 0, physicistsHermite 1 (-b*y/2) * Real.exp (-(a*y))) = -b/a^2) ∧
     (∀ (P : ℂ → ℂ) (L : ℂ), Tendsto P (𝓝 1) (𝓝 L) →
        Tendsto (fun z : ℂ => P z / Complex.Gamma (-z)) (𝓝 1) (𝓝 0))) ∧
    (∀ a b c D : ℝ, 0 < a → 0 < b → 0 < c → 0 < D →
      let r := Real.sqrt c
      ¬ Summable (sourceTerm a b r D) ∧ ¬ Summable (sourceTerm a (b/r) r D) ∧
      BorelSums (sourceTerm a b r D) (borelComplex a b r D) (integralValue a (b*r) c (-D)) ∧
      BorelSums (sourceTerm a (b/r) r D) (borelComplex a (b/r) r D) (integralValue a b c (-D)) ∧
      (integralValue a (b*r) c (-D) = integralValue a b c (-D) ↔ c = 1)) ∧
    (∀ a b r : ℝ, 0 < a → 0 < b → 0 < r → ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ D : ℝ, 0 < D →
      |integralValue a (b*r) (r^2) (-D) - ∑ n ∈ Finset.range N, sourceTerm a b r D n| ≤
        K / D^(N+1)) := by
  sorry

end
end OMA.S_mo_440673
