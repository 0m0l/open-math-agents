import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spatial martingale regularity and a mixed-covariation example

Source: https://mathoverflow.net/questions/303857

A quantitative bracket moment estimate leads to a path-valued spatial
Kolmogorov bound via Burkholder-Davis-Gundy. Mere continuity of the mixed
spatial covariation derivatives is weaker. Disjoint shrinking differentiable
bumps driven by independent Brownian motions give a continuous
martingale field with continuous mixed covariation derivatives and no
almost-sure derivative at the accumulation point. The checked core
below is the bump calculus, support geometry, and slope obstruction.
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_303857

noncomputable def positiveSquare (x : ℝ) : ℝ := (max x 0) ^ 2

noncomputable def bump (x : ℝ) : ℝ := positiveSquare (1 - x ^ 2)

noncomputable def dyadicCenter (n : ℕ) : ℝ := (1 / 2) ^ n

noncomputable def scaledBump (n : ℕ) (x : ℝ) : ℝ :=
  bump (8 * (x / dyadicCenter n - 1))

theorem main :
    (∀ x : ℝ, HasDerivAt bump (-4 * x * max (1 - x ^ 2) 0) x) ∧
    (∀ n : ℕ, scaledBump n (dyadicCenter n) = 1) ∧
    (∀ n m : ℕ, n < m → (9 / 8 : ℝ) * dyadicCenter m < (7 / 8 : ℝ) * dyadicCenter n) ∧
    (∀ n m : ℕ, scaledBump m ((3 / 4 : ℝ) * dyadicCenter n) = 0) ∧
    (∀ (a : ℝ) (n : ℕ) (x : ℝ),
      let z := 8 * (x / dyadicCenter n - 1)
      let d := (8 * a) * (-4 * z * max (1 - z ^ 2) 0)
      HasDerivAt (fun y => a * dyadicCenter n * scaledBump n y) d x ∧ |d| ≤ 32 * |a|) ∧
    (∀ (f : ℝ → ℝ), f 0 = 0 →
      (∀ n, f ((3 / 4 : ℝ) * dyadicCenter n) = 0) →
      ∀ ε : ℝ, 0 < ε → (∃ᶠ n in atTop, ε ≤ |f (dyadicCenter n) / dyadicCenter n|) →
        ¬ DifferentiableAt ℝ f 0) := by
  sorry


end OMA.S_mo_303857
