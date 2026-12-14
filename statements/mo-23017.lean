import Mathlib

/-! Relationship between geodesics and curvature lines on surfaces?
https://mathoverflow.net/questions/23017 -/
namespace OMA.S_mo_23017

abbrev V := Fin 3 → ℝ

def quad (a b c : ℝ) (p : V) : ℝ := a*p 0^2 + b*p 1^2 + c*p 2^2

def normal (a b c : ℝ) (p : V) : V := ![a*p 0,b*p 1,c*p 2]

-- For a quadric the derivative of its unit normal, modulo the normal
-- direction, is a nonzero scalar multiple of v ↦ normal a b c v.
def principal (a b c : ℝ) (p v : V) : Prop :=
  ∃ k l : ℝ, normal a b c v = k • v + l • normal a b c p

-- Unparameterized geodesic: tangential acceleration is proportional to velocity.
def Geod (a b c : ℝ) (r : ℝ → V) : Prop :=
  ∀ t, ∃ k l : ℝ, deriv (deriv r) t = k • deriv r t + l • normal a b c (r t)

theorem main :
    (∃ (a c : ℝ) (r : ℝ → V), 0 < a ∧ 0 < c ∧ a ≠ c ∧
      ContDiff ℝ 2 r ∧ (∀ t, quad a a c (r t) = 1) ∧
      (∀ t, deriv r t ≠ 0) ∧ (∀ t, principal a a c (r t) (deriv r t)) ∧
      ¬ Geod a a c r) ∧
    (∃ (r : ℝ → V), ContDiff ℝ 2 r ∧ (∀ t, quad 1 1 0 (r t) = 1) ∧
      (∀ t, deriv r t ≠ 0) ∧ Geod 1 1 0 r ∧
      ∀ t, ¬ principal 1 1 0 (r t) (deriv r t)) := by sorry
end OMA.S_mo_23017
