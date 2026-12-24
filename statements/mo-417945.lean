import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The proposed boundary estimate for the Dirichlet heat equation

Source: https://mathoverflow.net/questions/417945 (Tibeku, MathOverflow)
Credit: @JoakimMunkhammar

The second, local estimate in the question asserts that the constants depend only on
the domain, uniformly over the collar width, its slope bound, and the initial data.
Its restriction to smooth heat solutions on (0,π), up to time 1, is stated here.
The distance to the boundary is min(x,π-x). Smooth initial data vanishing at both
endpoints belong to H¹₀ on this interval. A counterexample in this class suffices for
the proposed general estimate. The preliminary global gradient estimate is a distinct
question.
-/

open Set MeasureTheory

namespace OMA.S_mo_417945

noncomputable def boundaryDist (x : ℝ) : ℝ := min x (Real.pi - x)

/-- Smooth Dirichlet solution up to the boundary, with the classical heat equation
on the interior and finite initial energy. The first coordinate is time. -/
def HeatSolution (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ (Function.uncurry u) ∧
  (∀ t ∈ Icc (0:ℝ) 1, u t 0 = 0 ∧ u t Real.pi = 0) ∧
  (∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ioo (0:ℝ) Real.pi,
    deriv (fun s => u s x) t = deriv (deriv (u t)) x) ∧
  IntervalIntegrable (fun x => (u 0 x)^2 + (deriv (u 0) x)^2) volume 0 Real.pi

theorem main : ∃ κ lam : ℝ, 0 < κ ∧ 0 < lam ∧
    ∀ u : ℝ → ℝ → ℝ, HeatSolution u → ∀ d₀ C₀ : ℝ, 0 < d₀ → 0 < C₀ →
      (∀ x ∈ Ioo (0:ℝ) Real.pi, boundaryDist x ≤ d₀ → |u 0 x| ≤ C₀ * boundaryDist x) →
      ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ioo (0:ℝ) Real.pi, boundaryDist x ≤ κ * d₀ →
        |u t x| ≤ lam * C₀ * boundaryDist x := by
  sorry

end OMA.S_mo_417945
