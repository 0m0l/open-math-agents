import Mathlib

namespace OMA.S_mo_394485

abbrev Velocity := ℤ × ℤ

def energy (p : Velocity) : ℤ := p.1 ^ 2 + p.2 ^ 2

def inBall (R : ℤ) (p : Velocity) : Prop := energy p ≤ R ^ 2

structure Collision where
  a : Velocity
  b : Velocity
  c : Velocity
  d : Velocity

def Collision.allowed (R : ℤ) (q : Collision) : Prop :=
  inBall R q.a ∧ inBall R q.b ∧ inBall R q.c ∧ inBall R q.d ∧
  q.a + q.b = q.c + q.d ∧ energy q.a + energy q.b = energy q.c + energy q.d

def Collision.change (q : Collision) (φ : Velocity → ℝ) : ℝ :=
  φ q.a + φ q.b - (φ q.c + φ q.d)

def Collision.flux (q : Collision) (x : Velocity → ℝ) : ℝ :=
  x q.c * x q.d - x q.a * x q.b

-- Each listed collision has a positive rate shared by both directions.
-- Testing the resulting time derivative against every observable is
-- equivalent to requiring each individual velocity's derivative to vanish.
def equilibrium (events : Finset Collision) (rate : Collision → ℝ)
    (x : Velocity → ℝ) : Prop :=
  ∀ φ : Velocity → ℝ, (∑ q ∈ events, rate q * q.flux x * q.change φ) = 0

def maxwell (x : Velocity → ℝ) (R : ℤ) : Prop :=
  ∃ α β γ δ : ℝ, ∀ p, inBall R p →
    x p = Real.exp (α + β * (p.1 : ℝ) + γ * (p.2 : ℝ) + δ * (energy p : ℝ))

-- Part (i) for the posted two-dimensional lattice-ball family,
-- with all momentum- and energy-preserving collisions enabled.
theorem main : ∀ (R : ℤ), 1 ≤ R → ∀ (events : Finset Collision),
    (∀ q, q ∈ events ↔ q.allowed R) →
    ∀ (rate : Collision → ℝ), (∀ q ∈ events, 0 < rate q) →
    ∀ (x : Velocity → ℝ), (∀ p, inBall R p → 0 < x p) →
    (equilibrium events rate x ↔ maxwell x R) := by
  sorry

end OMA.S_mo_394485
