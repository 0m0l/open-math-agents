import Mathlib
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Asymptotic directions of Brownian motion at its exit time

Krzysztof Burdzy, "My favorite open problems", Problem 1
(probabilistic version of McMillan's theorem in higher dimensions).
https://sites.math.washington.edu/~burdzy/open_mathjax.php
Credit: @huddster2000

Let `X` be `d`-dimensional Brownian motion started at the origin (its coordinates
are independent standard real Brownian motions), let `D` be an open set
containing the origin and `τ = inf {t > 0 : X_t ∉ D}` its exit time. The set `A`
of asymptotic directions of approach is the set of cluster points of
`(X_t - X_τ) / |X_t - X_τ|` as `t ↑ τ`. The question asks whether, for every
`d > 2` and every such `D`, almost surely `A` is either the whole unit sphere or
a (closed) hemisphere `{u : ⟪u, v⟫ ≥ 0}` of it. When `D` is unbounded the exit
time can be infinite in dimension `d > 2`; the assertion is then made on the
event that `X` leaves `D`, where `A` is defined.
-/

namespace OMA.S_burdzy_exit_directions_sphere_hemisphere

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal RealInnerProductSpace

/-- The path `t ↦ (X_1 t ω, …, X_d t ω)` in `ℝ^d`. -/
noncomputable def path {Ω : Type} {d : ℕ} (X : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => X i t ω)

/-- The times `t > 0` at which the path is outside `D`. -/
def exitTimes {Ω : Type} {d : ℕ} (X : Fin d → ℝ≥0 → Ω → ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (ω : Ω) : Set ℝ≥0 :=
  {t | 0 < t ∧ path X ω t ∉ D}

/-- The exit time `τ = inf {t > 0 : X_t ∉ D}` (meaningful when `exitTimes` is nonempty). -/
noncomputable def exitTime {Ω : Type} {d : ℕ} (X : Fin d → ℝ≥0 → Ω → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) : ℝ≥0 :=
  sInf (exitTimes X D ω)

/-- The set of asymptotic directions of approach: cluster points of
`(X_t - X_τ) / |X_t - X_τ|` as `t ↑ τ`. -/
def asymptoticDirections {Ω : Type} {d : ℕ} (X : Fin d → ℝ≥0 → Ω → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | MapClusterPt u (𝓝[<] (exitTime X D ω))
    (fun t => ‖path X ω t - path X ω (exitTime X D ω)‖⁻¹ •
      (path X ω t - path X ω (exitTime X D ω)))}

def IsSphereOrHemisphere {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  A = Metric.sphere 0 1 ∨
    ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      A = {u | u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ 0 ≤ ⟪u, v⟫}

theorem main : ∀ (d : ℕ), 2 < d → ∀ (D : Set (EuclideanSpace ℝ (Fin d))), IsOpen D → 0 ∈ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin d → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (X i) P) →
    iIndepFun (fun i ω t => X i t ω) P →
    ∀ᵐ ω ∂P, (exitTimes X D ω).Nonempty → IsSphereOrHemisphere (asymptoticDirections X D ω) := by
  sorry

end OMA.S_burdzy_exit_directions_sphere_hemisphere
