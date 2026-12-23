import Mathlib

/-!
# Exponential contraction of the projection onto a horosphere fails in Gromov hyperbolic spaces
Source: https://mathoverflow.net/questions/273746

The asker asks whether the exponential contraction of the nearest point projection onto a
horosphere (true in real hyperbolic space) holds in a `δ`-hyperbolic space `X`, in the form:
with `B` a horoball, `H` its horosphere and `π` the (assumed well-defined) nearest point
projection onto `H`, there is `α > 0` such that every path `γ` in `X ∖ B` staying at distance
`≥ k > 0` from `H` satisfies `l(π ∘ γ) ≤ e^{-α k} l(γ)`; and, in the edited form, that
`d(x, y) ≥ e^{α k} d(p, q)` when a path from `x` to `y` stays at distance `≥ k` from `H`
and `p = π x`, `q = π y`.

Answer proved below: both statements fail, so exponential contraction can only hold coarsely
(up to additive constants or a threshold on `d(p, q)`). Counterexample: the Euclidean strip
`ℝ × [0, 1]`, which is a geodesic `2`-hyperbolic space; for the ray `t ↦ (t, 0)` the Busemann
function is `(x, s) ↦ -x`, the horosphere is the segment `{0} × [0, 1]`, the nearest point
projection `(x, s) ↦ (0, s)` is well defined, and the vertical path `t ↦ (-2, t)` has the
same length (and the same endpoint distance) as its projection.

Conventions: Gromov product `(x | y)_w = (d(x, w) + d(y, w) - d(x, y)) / 2`; `δ`-hyperbolic
means the four-point condition `(x | y)_w ≥ min ((x | z)_w, (y | z)_w) - δ`; the Busemann
function of a geodesic ray `r` is `b(x) = lim_{t → ∞} (d(x, r t) - t)`, the horoball is
`{b ≤ 0}` and the horosphere is `{b = 0}`; the length of a path `γ` on `[0, 1]` is its
variation `eVariationOn γ [0, 1]`.
-/

namespace OMA.S_mo_273746

open Metric Filter

/-- The Gromov product `(x | y)_w`. -/
noncomputable def gromovProduct {X : Type*} [MetricSpace X] (w x y : X) : ℝ :=
  (dist x w + dist y w - dist x y) / 2

/-- `δ`-hyperbolicity (four-point condition). -/
def IsHyperbolic (X : Type*) [MetricSpace X] (δ : ℝ) : Prop :=
  ∀ w x y z : X, min (gromovProduct w x z) (gromovProduct w y z) - δ ≤ gromovProduct w x y

/-- Any two points are joined by a geodesic segment. -/
def IsGeodesicSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|

/-- A geodesic ray. -/
def IsGeodesicRay {X : Type*} [MetricSpace X] (r : ℝ → X) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (r s) (r t) = |s - t|

/-- The Busemann function of `r`. -/
noncomputable def busemann {X : Type*} [MetricSpace X] (r : ℝ → X) (x : X) : ℝ :=
  limUnder atTop (fun t => dist x (r t) - t)

/-- The horoball of `r`. -/
def horoball {X : Type*} [MetricSpace X] (r : ℝ → X) : Set X := {x | busemann r x ≤ 0}

/-- The horosphere of `r`. -/
def horosphere {X : Type*} [MetricSpace X] (r : ℝ → X) : Set X := {x | busemann r x = 0}

/-- `π` is the well-defined (unique) nearest point projection onto `H`. -/
def IsNearestProj {X : Type*} [MetricSpace X] (H : Set X) (π : X → X) : Prop :=
  ∀ x, π x ∈ H ∧ ∀ h ∈ H, h ≠ π x → dist x (π x) < dist x h

/-- The asker's first statement: exponential contraction of path lengths. -/
def ExpContraction (X : Type*) [MetricSpace X] : Prop :=
  ∀ δ : ℝ, IsHyperbolic X δ → IsGeodesicSpace X → ∀ r : ℝ → X, IsGeodesicRay r →
    ∀ π : X → X, IsNearestProj (horosphere r) π →
      ∃ α : ℝ, 0 < α ∧ ∀ k : ℝ, 0 < k → ∀ γ : ℝ → X, ContinuousOn γ (Set.Icc 0 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ horoball r ∧ k ≤ infDist (γ t) (horosphere r)) →
          eVariationOn (π ∘ γ) (Set.Icc 0 1) ≤
            ENNReal.ofReal (Real.exp (-(α * k))) * eVariationOn γ (Set.Icc 0 1)

/-- The asker's edited statement (without a threshold on `d(p, q)`). -/
def ExpDivergence (X : Type*) [MetricSpace X] : Prop :=
  ∀ δ : ℝ, IsHyperbolic X δ → IsGeodesicSpace X → ∀ r : ℝ → X, IsGeodesicRay r →
    ∀ π : X → X, IsNearestProj (horosphere r) π →
      ∃ α : ℝ, 0 < α ∧ ∀ k : ℝ, 0 < k → ∀ γ : ℝ → X, ContinuousOn γ (Set.Icc 0 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ horoball r ∧ k ≤ infDist (γ t) (horosphere r)) →
          Real.exp (α * k) * dist (π (γ 0)) (π (γ 1)) ≤ dist (γ 0) (γ 1)

theorem main : (¬ ∀ (X : Type) [MetricSpace X], ExpContraction X) ∧
    (¬ ∀ (X : Type) [MetricSpace X], ExpDivergence X) := by
  sorry

end OMA.S_mo_273746
