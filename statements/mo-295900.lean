import Mathlib

/-!
# Local isometry of complete length spaces that is not a covering map

Source: https://mathoverflow.net/questions/295900 (Dmitrii Korshunov, 22 March 2018).
Credit: @Andyi955

Let `π : E → X` be a surjective local isometry between complete length spaces, where a local
isometry means that every point `x : E` has an open neighborhood `U` mapped isometrically onto
an open neighborhood `π '' U` of `π x`. It is known that `π` is a covering map when `X` is
locally convex (every point has a neighborhood in which any two points are joined by a unique
geodesic). The question asks whether this local convexity hypothesis can be dropped, or
whether a counterexample exists.

Conventions:
- A metric space `X` is a length space (`IsLengthSpace X`) when the distance `edist x y`
  between any two points equals the infimum of the lengths (total variations `eVariationOn`)
  of continuous paths `γ : Path x y` joining `x` and `y`. Since `edist x y < ⊤` for all
  `x, y : X`, this automatically implies that `X` is path-connected (when nonempty).
- A map `π : E → X` is a local isometry (`IsLocalIsometry π`) when every `x : E` has an
  open neighborhood `U` whose image `π '' U` is open in `X` and on which `π` preserves all
  distances.
- Covering maps are formalized using Mathlib's `IsCoveringMap`.
- The spaces `E` and `X` are quantified in `Type`.
-/

namespace OMA.S_mo_295900

/-- The length of a continuous path `γ : Path x y`, defined as its total variation on `[0, 1]`. -/
noncomputable def pathLength {X : Type*} [MetricSpace X] {x y : X} (γ : Path x y) : ENNReal :=
  eVariationOn γ Set.univ

/-- A metric space `X` is a length space (intrinsic metric space) if the distance between any
two points equals the infimum of the lengths of continuous paths joining them. -/
def IsLengthSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, edist x y = ⨅ γ : Path x y, pathLength γ

/-- A map `π : E → X` between metric spaces is a local isometry if every point `x : E` has an
open neighborhood `U` mapped isometrically onto an open neighborhood `π '' U` of `π x`. -/
def IsLocalIsometry {E X : Type*} [MetricSpace E] [MetricSpace X] (π : E → X) : Prop :=
  ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ IsOpen (π '' U) ∧
    ∀ a ∈ U, ∀ b ∈ U, dist (π a) (π b) = dist a b

/-- Every surjective local isometry between complete length spaces is a covering map. -/
theorem main :
    ∀ (E X : Type) [MetricSpace E] [MetricSpace X] [CompleteSpace E] [CompleteSpace X]
      (π : E → X),
      IsLengthSpace E → IsLengthSpace X →
      Function.Surjective π → IsLocalIsometry π →
      IsCoveringMap π := by
  sorry

end OMA.S_mo_295900
