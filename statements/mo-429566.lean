import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# A complementarity step for the two pendulums with unilateral contact

Source: https://mathoverflow.net/questions/429566

Both bobs have unit arm length and equal positive mass. The common angle
chart has increasing horizontal coordinate. We use the stated gravitational
potential and a frictionless, fully inelastic normal time step. The only
restriction on the step is that both free predictors lie in the angle chart.
The theorem verifies the contact impulse, preservation of the circle
constraints, and the variational characterization of the update.
-/

open Set
noncomputable section
namespace OMA.S_mo_429566

def angleChart : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)

def freePredictor (h g q v : ℝ) : ℝ := q + h * (v - h * g * Real.sin q)

/-- The two equality-constrained coordinates of a unit-length pendulum. -/
def bob (q : ℝ) : ℝ × ℝ := (Real.sin q, Real.cos q)

def approachVelocity (h g q v : ℝ) : ℝ := v - h * g * Real.sin q

def kineticDistance (m p₁ p₂ a b : ℝ) : ℝ :=
  m / 2 * ((a - p₁)^2 + (b - p₂)^2)

/-- A unilateral, frictionless step. The momentum impulse is nonnegative,
and complementary to the final angular gap. -/
def contactStep (m h p₁ p₂ : ℝ) (s : ℝ × ℝ × ℝ) : Prop :=
  let (a,b,J) := s
  m * (a - p₁) = h * J ∧ m * (b - p₂) = -(h * J) ∧
  b ≤ a ∧ 0 ≤ J ∧ J * (a - b) = 0

theorem main :
    ∀ m h g q₁ q₂ v₁ v₂ : ℝ, 0 < m → 0 < h →
    let p₁ := freePredictor h g q₁ v₁
    let p₂ := freePredictor h g q₂ v₂
    p₁ ∈ angleChart → p₂ ∈ angleChart →
    let δ := max 0 ((p₂ - p₁) / 2)
    let a := p₁ + δ
    let b := p₂ - δ
    let J := m * δ / h
    contactStep m h p₁ p₂ (a,b,J) ∧
    (∀ s, contactStep m h p₁ p₂ s → s = (a,b,J)) ∧
    a ∈ angleChart ∧ b ∈ angleChart ∧
    (bob b).1 ≤ (bob a).1 ∧
    J * ((bob a).1 - (bob b).1) = 0 ∧
    m * ((a - q₁) / h - approachVelocity h g q₁ v₁) = J ∧
    m * ((b - q₂) / h - approachVelocity h g q₂ v₂) = -J ∧
    (∀ q : ℝ, HasDerivAt (fun θ => -(m*g*Real.cos θ)) (m*g*Real.sin q) q) ∧
    (bob a).1^2 + (bob a).2^2 = 1 ∧
    (bob b).1^2 + (bob b).2^2 = 1 ∧
    (∀ u w : ℝ, w ≤ u → kineticDistance m p₁ p₂ a b ≤ kineticDistance m p₁ p₂ u w) := by
  sorry

end OMA.S_mo_429566
