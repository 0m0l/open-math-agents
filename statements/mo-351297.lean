import Mathlib

namespace OMA.S_mo_351297
open MeasureTheory Set Laplacian
noncomputable section
namespace BallPDE

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev FieldOn (n : ℕ) := Space n → ℝ
def ball (n : ℕ) := Metric.ball (0 : Space n) 1

/-- Dirichlet Rayleigh infimum on the dense test space of H₀¹. -/
def first (n : ℕ) : ℝ :=
  sInf {r | ∃ v : FieldOn n, ContDiff ℝ ⊤ v ∧ HasCompactSupport v ∧
    tsupport v ⊆ ball n ∧ 0 < (∫ x in ball n, v x ^ 2) ∧
    r = (∫ x in ball n, ‖fderiv ℝ v x‖ ^ 2) / (∫ x in ball n, v x ^ 2)}

def admissible (n : ℕ) (p : ℝ) : Prop :=
  3 ≤ n ∧ 1 < p ∧ p < ((n : ℝ) + 2) / ((n : ℝ) - 2)

variable {n : ℕ}

/-- Real classical solutions, with the ordinary real power on its domain.
At integral exponents there is no sign restriction. -/
def solution (p t : ℝ) (u : FieldOn n) : Prop :=
  ContDiffOn ℝ 2 u (Metric.closedBall 0 1) ∧
  (∀ x ∈ Metric.sphere (0 : Space n) 1, u x = 0) ∧
  (∀ x ∈ ball n, (0 ≤ u x ∨ ∃ k : ℕ, p = (k : ℝ)) ∧
    -(Δ u) x = t * u x + u x ^ p) ∧
  0 < (∫ x in ball n, u x ^ 2)

def energy (p t : ℝ) (u : FieldOn n) : ℝ :=
  ∫ x in ball n, (‖fderiv ℝ u x‖ ^ 2 - t * u x ^ 2) / 2 -
    u x * u x ^ p / (p + 1)

def ground (p t : ℝ) (u : FieldOn n) : Prop :=
  solution p t u ∧ ∀ v : FieldOn n, solution p t v → energy p t u ≤ energy p t v

def family (p : ℝ) (U : ℝ → FieldOn n) : Prop :=
  ∀ t ∈ Ioo 0 (first n), ground p t (U t)

def pairing (v u : FieldOn n) : ℝ := ∫ x in ball n, v x * u x

end BallPDE

open BallPDE

/-- Negative answer for arbitrary indexing. Grant the question's variational
existence assumption throughout its parameter range. Even a scalar L² pairing
can fail to have a derivative at 1. No positive branch is prescribed. -/
theorem main :
    (∀ (n : ℕ) (p : ℝ), admissible n p →
      1 < first n ∧ ∀ t ∈ Ioo 0 (first n), ∃ u : FieldOn n, ground p t u) →
    ∃ (n : ℕ) (p : ℝ), admissible n p ∧ 1 < first n ∧
      ∃ (U : ℝ → FieldOn n) (v : FieldOn n), family p U ∧
        ContDiffOn ℝ 2 v (Metric.closedBall 0 1) ∧
        ¬ ContinuousAt (fun t => pairing v (U t)) 1 ∧
        ¬ DifferentiableAt ℝ (fun t => pairing v (U t)) 1 := by sorry

end
end OMA.S_mo_351297
