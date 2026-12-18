import Mathlib

noncomputable section
open scoped Interval

namespace OMA.S_mo_70379

structure Parameters where
  mu : ℝ
  sigma : ℝ
  rho : ℝ
  lambda : ℝ
  D1 : ℝ
  D2 : ℝ

def Admissible (p : Parameters) : Prop :=
  0 < p.sigma ∧ 0 < p.rho ∧ p.rho < p.mu ∧
    p.mu < p.rho + p.lambda ∧ 0 < p.D2 ∧ p.D2 < p.D1

def Data (g₁ g₂ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 g₁ ∧ ContDiff ℝ 2 g₂ ∧
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ x, (0 ≤ g₁ x ∧ g₁ x ≤ C₁) ∧ (0 ≤ g₂ x ∧ g₂ x ≤ Real.exp x * C₂)

def linOp (a b c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * f x - b * deriv f x - a * deriv (deriv f) x

def diffusion (p : Parameters) : ℝ := p.sigma ^ 2 / 2

def drift (p : Parameters) : ℝ := p.mu - diffusion p

def discount (p : Parameters) : ℝ := p.rho + p.lambda

def residual (p : Parameters) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  linOp (diffusion p) (drift p) (discount p) f x - p.lambda * g x

def Solution (p : Parameters) (g₁ g₂ f₁ f₂ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f₁ ∧ ContDiff ℝ 2 f₂ ∧ ∀ x,
    min (residual p g₁ f₁ x) (f₁ x - f₂ x + Real.exp x * p.D1) = 0 ∧
    min (residual p g₂ f₂ x) (f₂ x - f₁ x - Real.exp x * p.D2) = 0

def gapResidual (p : Parameters) (g₁ g₂ v : ℝ → ℝ) (x : ℝ) : ℝ :=
  linOp (diffusion p) (p.mu + diffusion p) (p.rho + p.lambda - p.mu) v x -
    p.lambda * Real.exp (-x) * (g₂ x - g₁ x)

def GapSolution (p : Parameters) (g₁ g₂ v : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 v ∧ ∀ x,
    p.D2 ≤ v x ∧ v x ≤ p.D1 ∧
      (v x < p.D1 → 0 ≤ gapResidual p g₁ g₂ v x) ∧
      (p.D2 < v x → gapResidual p g₁ g₂ v x ≤ 0)

def rootPlus (a b c : ℝ) : ℝ := (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)

def rootMinus (a b c : ℝ) : ℝ := (-b - Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)

/-- The continuation formula written with separated exponential factors.
The two integrals are oriented, so the same formula applies for negative x. -/
def continuation (a b c : ℝ) (q : ℝ → ℝ) (Bplus Bminus x : ℝ) : ℝ :=
  let r := rootPlus a b c
  let s := rootMinus a b c
  let J := fun k => Real.exp (k * x) * ∫ t in (0 : ℝ)..x, Real.exp (-k * t) * q t
  Bplus * Real.exp (r * x) + Bminus * Real.exp (s * x) - (J r - J s) / (a * (r - s))

def upper (p : Parameters) (x : ℝ) : ℝ := Real.exp x * p.D1

def lower (p : Parameters) (x : ℝ) : ℝ := Real.exp x * p.D2

def upperExcess (p : Parameters) (g₁ g₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  p.lambda * (g₂ x - g₁ x) - (discount p - p.mu) * upper p x

def lowerExcess (p : Parameters) (g₁ g₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (discount p - p.mu) * lower p x - p.lambda * (g₂ x - g₁ x)

/-- A union of connected components of the open set where the excess is positive.
The two topological tests express relative openness and closedness in that set. -/
def AllowedRegion (S : Set ℝ) (excess : ℝ → ℝ) : Prop :=
  (∀ x ∈ S, 0 < excess x) ∧ IsOpen S ∧ IsClosed (S ∪ {x | excess x ≤ 0})

open Classical in
def restricted (S : Set ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ S then v x else 0

def forcing (p : Parameters) (g : ℝ → ℝ) (S : Set ℝ) (excess : ℝ → ℝ) (x : ℝ) : ℝ :=
  p.lambda * g x + restricted S excess x

def gapCandidate (p : Parameters) (g₁ g₂ : ℝ → ℝ) (U L : Set ℝ) (A B : ℝ) : ℝ → ℝ :=
  continuation (diffusion p) (drift p) (discount p)
    (fun x => forcing p g₂ L (lowerExcess p g₁ g₂) x -
      forcing p g₁ U (upperExcess p g₁ g₂) x) A B

def firstCandidate (p : Parameters) (g₁ g₂ : ℝ → ℝ) (U : Set ℝ) (C E : ℝ) : ℝ → ℝ :=
  continuation (diffusion p) (drift p) (discount p)
    (forcing p g₁ U (upperExcess p g₁ g₂)) C E

/-- A free-boundary test in terms of the data: select the regions of strictly
positive switching residual from the components of the data-defined positive
excess sets, and choose two real constants for the gap. The remaining tests
are pointwise evaluations of an explicit quadrature; there is no unknown
differentiable function or differential equation to solve. -/
def Certificate (p : Parameters) (g₁ g₂ : ℝ → ℝ) (U L : Set ℝ) (A B : ℝ) : Prop :=
  AllowedRegion U (upperExcess p g₁ g₂) ∧ AllowedRegion L (lowerExcess p g₁ g₂) ∧
  ∀ x, let w := gapCandidate p g₁ g₂ U L A B x
    lower p x ≤ w ∧ w ≤ upper p x ∧
      (x ∈ U → w = upper p x) ∧ (x ∈ L → w = lower p x)

def exampleParameters : Parameters := ⟨2, Real.sqrt 2, 1, 2, 2, 1⟩

/-- The characteristic roots are centered at -b/(2a), not b/(2a).
The corrected continuation formula gives all solutions of the linear ODE.
For a coupled classical solution, choose a certificate and two arbitrary
common-mode constants, then reconstruct both functions by quadrature.
Every coupled classical solution is obtained this way. The example shows
that the admissibility assumptions alone do not guarantee a certificate. -/
theorem main :
    (∀ (a b c : ℝ), 0 < a → 0 < c →
      let r := rootPlus a b c
      let s := rootMinus a b c
      s < r ∧ a * r ^ 2 + b * r - c = 0 ∧ a * s ^ 2 + b * s - c = 0 ∧
      ∀ (q : ℝ → ℝ), Continuous q →
        (∀ Bplus Bminus x, continuation a b c q Bplus Bminus x =
          Bplus * Real.exp (r * x) + Bminus * Real.exp (s * x) -
            (∫ t in (0 : ℝ)..x, q (x - t) * (Real.exp (r * t) - Real.exp (s * t))) /
              (a * (r - s))) ∧
        (∀ f : ℝ → ℝ, (ContDiff ℝ 2 f ∧ linOp a b c f = q) ↔
          ∃ Bplus Bminus, f = continuation a b c q Bplus Bminus)) ∧
    (∀ (p : Parameters) (g₁ g₂ : ℝ → ℝ), Admissible p → Data g₁ g₂ →
      ((∃ f₁ f₂, Solution p g₁ g₂ f₁ f₂) ↔ ∃ U L A B, Certificate p g₁ g₂ U L A B) ∧
      (∀ f₁ f₂, Solution p g₁ g₂ f₁ f₂ ↔
        ∃ U L A B C E, Certificate p g₁ g₂ U L A B ∧
          f₁ = firstCandidate p g₁ g₂ U C E ∧
          f₂ = fun x => f₁ x + gapCandidate p g₁ g₂ U L A B x)) ∧
    (Admissible exampleParameters ∧ Data (fun _ => 3 / 2) (fun x => 2 * Real.exp x) ∧
      ¬ ∃ f₁ f₂, Solution exampleParameters (fun _ => 3 / 2) (fun x => 2 * Real.exp x) f₁ f₂) := by
  sorry

end OMA.S_mo_70379
