import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Boundary gradient upper bound for a moving-boundary heat equation

Left to Solve: https://lefttosolve.com/p/mo-307473
MathOverflow: https://mathoverflow.net/questions/307473

This is the open upper-bound direction of the proposed sharp order
(1-t)^(α-1/2), for the nonnegative-data regime of the comparison argument.
-/

open Set

namespace OMA.S_mo_307473

noncomputable def boundary (α t : ℝ) : ℝ := Real.rpow (1-t) α

def interior (α : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ p.2 < boundary α p.1}

def parabolicDomain (α : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < 1 ∧ p.2 ≤ boundary α p.1}

def IsInitialData (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Iic 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
  (∃ M > 0, ∀ x ≤ 1, 0 ≤ f x ∧ f x ≤ M) ∧
  ∃ x < 1, 0 < f x

/-- Bounded classical solution up to, but not including, the terminal
time. At each earlier lateral boundary point the one-sided spatial
derivative exists. -/
def IsHeatSolution (α : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (parabolicDomain α) ∧
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (interior α) ∧
  (∃ M > 0, ∀ p ∈ parabolicDomain α, |u p.1 p.2| ≤ M) ∧
  (∀ x ≤ 1, u 0 x = f x) ∧
  (∀ t ∈ Ico (0 : ℝ) 1, u t (boundary α t) = 0) ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableWithinAt ℝ (u t)
    (Iic (boundary α t)) (boundary α t)) ∧
  ∀ p ∈ interior α,
    deriv (fun t => u t p.2) p.1 = (1 / 2) * deriv (deriv (u p.1)) p.2

/-- Proposed upper bound; neither the weaker α−1 estimate nor the
corresponding lower bound is repeated as a target. -/
theorem main :
    ∀ (α : ℝ), 0 < α → α < 1 / 2 →
      ∀ (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsInitialData f → IsHeatSolution α f u →
      ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ →
          |derivWithin (u t) (Iic (boundary α t)) (boundary α t)| ≤
          C * Real.rpow (1-t) (α - 1 / 2) := by
  sorry

end OMA.S_mo_307473

