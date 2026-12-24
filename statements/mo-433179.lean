import Mathlib
namespace OMA.S_mo_433179

open Filter Topology Asymptotics
open scoped Filter
noncomputable section

def point (t : ℝ) : ℂ := 1/2 + (t : ℂ) * Complex.I

-- Evaluate both phases at the displaced arguments.
def pairB (s : ℂ) : ℂ :=
  Complex.exp (Complex.arg (completedRiemannZeta s) * Complex.I) +
  Complex.exp (Complex.arg (completedRiemannZeta (1-s)) * Complex.I)

def lhs (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  t / (2 * Real.pi) * Real.log (t / (2 * Real.pi * Real.exp 1)) + a t / Real.pi

def polarAt (z : ℂ) (u : ℝ) : Prop :=
  (‖z‖ : ℂ) * Complex.exp (u * Complex.I) = z

def zetaLimit (t u : ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ᶠ d : ℝ in 𝓝[>] 0, polarAt (riemannZeta (point t + d)) (v d)) ∧
    Tendsto v (𝓝[>] 0) (𝓝 u)

-- g is the unwrapped Riemann-Siegel theta. Stirling's estimate is given in the question.
def remainder (g : ℝ → ℝ) (t : ℝ) : ℝ := g t / Real.pi - lhs (fun _ => 0) t + 1/8

def siegelPhase (g : ℝ → ℝ) : Prop :=
  AnalyticOnNhd ℝ g Set.univ ∧ g 0 = 0 ∧
  ∀ t, polarAt (Complex.Gamma (point t / 2)) (g t + t / 2 * Real.log Real.pi)

def lineZeros (x y : ℝ) : Set ℝ :=
  {t | x < t ∧ t ≤ y ∧ riemannZeta (point t) = 0}

def zeroCount (x y : ℝ) : ℕ :=
  ∑ᶠ t ∈ lineZeros x y, analyticOrderNatAt riemannZeta (point t)

-- D may consist of zero heights (labels) or nonzero heights (staircase).
def localSteps (D : Set ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x < y → (¬ ∃ z ∈ D, x < z ∧ z < y ∧
    (lineZeros x z).Nonempty ∧ (lineZeros z y).Nonempty) →
      F y - F x = zeroCount x y

def exactIndex (g a : ℝ → ℝ) (t : ℝ) : ℝ :=
  (g t + a t) / Real.pi + 3/2

def betweenZeros : Set ℝ := {t | 0 < t ∧ riemannZeta (point t) ≠ 0}

def branch (a : ℝ → ℝ) : Prop := ∀ t : ℝ, 0 < t → zetaLimit t (a t)
def heights : Set ℝ := {t | 0 < t ∧ riemannZeta (point t) = 0}
def phaseLabel (g a : ℝ → ℝ) (t : ℝ) (n : ℤ) : Prop :=
  g t + a t = ((n : ℝ) - 3/2) * Real.pi
def corrected (g a : ℝ → ℝ) (t : ℝ) := lhs a t + remainder g t

-- External analytic input in radians (Brent 2019, Riemann-Siegel expansion).
def stirlingBound (g : ℝ → ℝ) (C t : ℝ) : Prop :=
  |g t - (t / 2 * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8)
    - 1 / (48 * t)| ≤ C / t ^ 3

def conclusions (g a : ℝ → ℝ) : Prop :=
  (∀ t ∈ heights, ∃ v : ℝ → ℝ,
    (∀ᶠ d : ℝ in 𝓝[>] 0, polarAt (riemannZeta (point t + d)) (v d)) ∧
    Tendsto v (𝓝[>] 0) (𝓝 (a t)) ∧
    ∀ n : ℤ, phaseLabel g a t n ↔
      Tendsto (fun d => g t + v d) (𝓝[>] 0) (𝓝 (((n : ℝ) - 3/2) * Real.pi))) ∧
  (∀ t ∈ heights, ∀ n : ℤ, phaseLabel g a t n →
    lhs a t - ((n : ℝ) - 11/8) = -remainder g t ∧
    (lhs a t = (n : ℝ) - 11/8 ↔ remainder g t = 0)) ∧
  (∀ C : ℝ, (∀ᶠ t in atTop, stirlingBound g C t) →
    ∀ᶠ t in atTop, t ∈ heights → ∀ n : ℤ, phaseLabel g a t n →
      |lhs a t - ((n : ℝ) - 11/8) + 1 / (48 * Real.pi * t)| ≤ C / (Real.pi * t ^ 3) ∧
      lhs a t < (n : ℝ) - 11/8 - 1 / (96 * Real.pi * t) ∧
      lhs a t ≠ (n : ℝ) - 11/8) ∧
  (∀ D : Set ℝ, localSteps D (exactIndex g a) →
    MonotoneOn (corrected g a) D ∧
    (MonotoneOn (lhs a) D ↔ ∀ x ∈ D, ∀ y ∈ D, x < y →
      remainder g y - remainder g x ≤ (zeroCount x y : ℝ))) ∧
  (DifferentiableAt ℝ a 0 → localSteps betweenZeros (exactIndex g a) →
    ¬ MonotoneOn (lhs a) betweenZeros ∧ MonotoneOn (corrected g a) betweenZeros) ∧
  (∀ n₀ : ℤ, (∀ t ∈ heights, ∃ n, phaseLabel g a t n) →
    StrictMonoOn (corrected g a) heights →
    (∃ b ∈ heights, phaseLabel g a b n₀) →
    (∀ n : ℤ, ∃ y ∈ heights, (n : ℝ) ≤ exactIndex g a y) →
    (∀ x ∈ heights, ∀ y ∈ heights, x < y → 1 < corrected g a y - corrected g a x →
      ∃ z ∈ heights, x < z ∧ z < y) →
    ∀ n : ℤ, n₀ ≤ n → ∃! t, t ∈ heights ∧ corrected g a t = (n : ℝ) - 11/8)

end

theorem main :
    (∃ a, branch a ∧ DifferentiableAt ℝ a 0) ∧
    (∀ g, siegelPhase g → ∀ a, branch a → conclusions g a) ∧
    (∀ t, ∀ᶠ d : ℝ in 𝓝[>] 0, completedRiemannZeta (point t + d) ≠ 0) ∧
    (∀ t, ¬ Tendsto (fun d : ℝ => pairB (point t + d)) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ t, ∃ u, zetaLimit t u) ∧
    (∃ a : ℝ → ℝ, DifferentiableAt ℝ a 0 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      polarAt (riemannZeta (point t)) (a t)) ∧
    (∀ a : ℝ → ℝ, DifferentiableAt ℝ a 0 → ¬ MonotoneOn (lhs a) (Set.Ioi 0)) ∧
    (∃ f : ℝ → ℝ, StrictMono f ∧ Tendsto f atTop atTop ∧
      ∀ t, f t ≠ 1) ∧
    (∀ g, siegelPhase g →
      (¬ ∀ᶠ t in atTop, remainder g t = 0) ∧
      (∀ (a : ℝ → ℝ) (t n : ℝ), g t + a t = (n - 3/2) * Real.pi ↔
        lhs a t + remainder g t = n - 11/8) ∧
      (remainder g =O[atTop] (fun t => t⁻¹) →
        ∀ (D : Set ℝ) (a N : ℝ → ℝ),
        (∀ t ∈ D, exactIndex g a t = N t) →
        (fun t => lhs a t - (N t - 11/8)) =O[atTop ⊓ 𝓟 D] (fun t => t⁻¹)) ∧
      -- Equation (14): one reference value fixes the half-unit shift.
      (remainder g =O[atTop] (fun t => t⁻¹) →
        ∀ a : ℝ → ℝ, localSteps betweenZeros (exactIndex g a) →
        (∃ b ∈ betweenZeros, exactIndex g a b = (zeroCount 0 b : ℝ) + 1/2) →
        (fun t => (zeroCount 0 t : ℝ) - (lhs a t + 7/8))
          =O[atTop ⊓ 𝓟 betweenZeros] (fun t => t⁻¹))) ∧
    (∀ D : Set ℝ, D ⊆ Set.Ioi 0 → ∀ F : ℝ → ℝ,
      (∃ C : ℝ, ∀ t ∈ D, F t = (zeroCount 0 t : ℝ) + C) ↔ localSteps D F) := by sorry
end OMA.S_mo_433179
