import Mathlib

/-!
Source: https://mathoverflow.net/questions/165318

The asserted estimate fails on the unit disk for the square nonlinearity, even for
nonnegative data and solutions bounded by one. At times zero and one the positive
smooth multiplier `h(t) = 1 + 3t` takes the values one and four, respectively.
The real scalar `M` in the endpoint estimate is the proposed norm of `F(1) - F(0)`.
-/

namespace OMA.S_mo_165318

open MeasureTheory Set InnerProductSpace
open scoped Real

noncomputable section

def point : ℝ → ℂ := circleMap 0 1

def trace (U : ℂ → ℝ) (θ : ℝ) : ℝ := U (point θ)

def boundaryNorm (u : ℝ → ℝ) : ℝ := ∫ θ in 0..2 * π, |u θ|

def disk : Set ℂ := Metric.ball 0 1

def SquareExtension (u : ℝ → ℝ) (U : ℂ → ℝ) (d : ℝ → ℝ) : Prop :=
  Continuous U ∧ HarmonicOnNhd U disk ∧
  (∀ θ, trace U θ = (u θ)^2) ∧
  Continuous d ∧ ∀ θ, HasDerivAt (fun r : ℝ => U ((r : ℂ) * point θ)) (d θ) 1

def Admissible (u : ℝ → ℝ) : Prop :=
  Continuous u ∧ (∀ θ, u θ ∈ Icc 0 1) ∧ ∃ U d, SquareExtension u U d

def IsResolvent (τ : ℝ) (g u : ℝ → ℝ) : Prop :=
  Continuous u ∧ (∀ θ, u θ ∈ Icc 0 1) ∧
  ∃ U d, SquareExtension u U d ∧ ∀ θ, u θ + τ * d θ = g θ

theorem main :
    (∀ (u d e : ℝ → ℝ) (U V : ℂ → ℝ),
      SquareExtension u U d → SquareExtension u V e → d = e) ∧
    (∀ τ > 0, ∀ g u v : ℝ → ℝ, IsResolvent τ g u → IsResolvent τ g v → u = v) ∧
    (¬ ∃ M : ℝ, 0 ≤ M ∧ ∃ L : ℝ → ℝ, Monotone L ∧
      (∀ r ≥ 0, 0 ≤ L r) ∧ ∀ τ > 0, ∀ g u v : ℝ → ℝ, Admissible g →
        IsResolvent τ g u → IsResolvent (4 * τ) g v →
          boundaryNorm (fun θ => u θ - v θ) ≤ τ * M * L (boundaryNorm g)) := by
  sorry

end
end OMA.S_mo_165318
