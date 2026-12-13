import Mathlib

/-!
# Semiconcavity of the squared distance along non-minimizing geodesics
Source: https://mathoverflow.net/questions/389433

The asker quotes the semiconcavity inequality of the squared distance (Lemma 3.2 of the cited paper,
stated there for compact Alexandrov spaces, with constant `C = sqrt (1 + diam ^ 2)`): there is `C > 0`
such that for every point `x` and every MINIMIZING constant-speed geodesic `γ` on `[0,1]`,
  `d(x, γ t)^2 ≥ (1-t) d(x, γ 0)^2 + t d(x, γ 1)^2 - C t (1-t) d(γ 0, γ 1)^2`.
They ask whether the weaker inequality, in which `d(γ 0, γ 1)^2` is replaced by the squared speed
`|γ'(0)|^2`, holds along every constant-speed geodesic on `[0,1]`, NOT necessarily minimizing.

Answer: yes, with the same constant `C`. We prove this in metric form. Suppose a metric space
satisfies the quoted inequality along all minimizing constant-speed geodesics (`IsMinGeodesic`).
Let `γ` be a local geodesic of speed `L` on `[0,1]` (`IsLocalGeodesic`: near each of its points it
is minimizing with constant speed `L`; a Riemannian geodesic with `|γ'| = L` is exactly such a
curve, since it is minimizing on small subintervals). Then for every `x` and `t ∈ [0,1]`,
  `d(x, γ t)^2 ≥ (1-t) d(x, γ 0)^2 + t d(x, γ 1)^2 - C t (1-t) L^2`.
Idea of the proof: `s ↦ d(x, γ s)^2 - C L^2 s^2` is concave near each point of `[0,1]`, hence
(being continuous) concave on all of `[0,1]`.
-/

namespace OMA.S_mo_389433

universe u

/-- `σ` is a minimizing constant-speed geodesic on `[0,1]`:
`d(σ s, σ s') = |s - s'| d(σ 0, σ 1)` for all `s, s' ∈ [0,1]`. -/
def IsMinGeodesic {X : Type u} [MetricSpace X] (σ : ℝ → X) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
    dist (σ s) (σ s') = |s - s'| * dist (σ 0) (σ 1)

/-- `γ` is a local geodesic of speed `L` on `[0,1]`: every `t ∈ [0,1]` has a neighbourhood
in `[0,1]` on which `γ` is minimizing with constant speed `L`. -/
def IsLocalGeodesic {X : Type u} [MetricSpace X] (γ : ℝ → X) (L : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
    |s - t| < ε → |s' - t| < ε → dist (γ s) (γ s') = L * |s - s'|

theorem main : ∀ (X : Type u) [MetricSpace X] (C : ℝ),
    (∀ (x : X) (σ : ℝ → X), IsMinGeodesic σ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist x (σ t) ^ 2 ≥ (1 - t) * dist x (σ 0) ^ 2 + t * dist x (σ 1) ^ 2
        - C * t * (1 - t) * dist (σ 0) (σ 1) ^ 2) →
    ∀ (γ : ℝ → X) (L : ℝ), IsLocalGeodesic γ L →
    ∀ (x : X), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist x (γ t) ^ 2 ≥ (1 - t) * dist x (γ 0) ^ 2 + t * dist x (γ 1) ^ 2
        - C * t * (1 - t) * L ^ 2 := by
  sorry

end OMA.S_mo_389433
