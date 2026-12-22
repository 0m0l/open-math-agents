import Mathlib

/-!
# MathOverflow 360595: Which metric spaces embed isometrically in $\ell_p$?

Source: https://mathoverflow.net/questions/360595
Credit: @YevhenDiachenko0

The post observes that in `ℓ_p(α)` any two points are joined by a unique geodesic, calls this
condition necessary for a metric space to embed isometrically in some `ℓ_p(α)`, and asks:
is it also sufficient?

Conventions. A geodesic from `x` to `y` is an isometric map of the interval `[0, dist x y]`
into the space, starting at `x` and ending at `y` (the standard meaning in metric geometry);
the condition says that for all `x, y` such a map exists and is unique on that interval.
`ℓ_p(α)` is Mathlib's `lp (fun _ : α => ℝ) p`. The exponent ranges over `1 < p < ∞`, the range
in which `ℓ_p` is strictly convex, as the post's discussion of unique geodesics presupposes
(in `ℓ_1` geodesics are not unique). The claim is stated in its weakest form: some such `p`
and some index type `α` work. Index types are taken in `Type`; this loses nothing for spaces
of cardinality at most the continuum.
-/

namespace OMA.S_mo_360595

/-- `γ`, restricted to `[0, dist x y]`, is a geodesic from `x` to `y`. -/
def IsGeodesic {X : Type} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0:ℝ) (dist x y), ∀ t ∈ Set.Icc (0:ℝ) (dist x y),
      dist (γ s) (γ t) = |s - t|

/-- Any two points are joined by a unique geodesic. -/
def UniquelyGeodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, IsGeodesic x y γ ∧
    ∀ γ' : ℝ → X, IsGeodesic x y γ' → Set.EqOn γ' γ (Set.Icc (0:ℝ) (dist x y))

theorem main : ∀ (X : Type) [MetricSpace X], UniquelyGeodesic X →
    ∃ (p : ENNReal) (hp : Fact (1 ≤ p)) (α : Type) (f : X → lp (fun _ : α => ℝ) p),
      1 < p ∧ p < ⊤ ∧ Isometry f := by
  sorry

end OMA.S_mo_360595
