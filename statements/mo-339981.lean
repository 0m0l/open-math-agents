import Mathlib

/-!
# Proximal isometries in CAT(-1) metric spaces

Source: https://mathoverflow.net/questions/339981

Let a discrete group `Γ` act by isometries on a complete CAT(-1) metric space
`X`. Assume that the set of points of its ideal boundary fixed by every group
element does not have exactly one element. For each basepoint `p` in `X`, is
there a finite set `F ⊆ Γ` and a real `D ≥ 0` such that for every `γ ∈ Γ`
some `f ∈ F` satisfies
`|d(p, (γf) • p) - inf_{x ∈ X} d(x, (γf) • x)| ≤ D`?

The action is the action induced by the representation. The ideal boundary
consists of classes of unit-speed geodesic rays under bounded equal-time
distance. The hypothesis expresses the absence of a unique fixed class.
-/

namespace OMA.S_mo_339981
open scoped NNReal

/-- A unit-speed geodesic segment, with values outside its interval ignored. -/
def IsSegment {X : Type*} [MetricSpace X] (x y : X) (c : ℝ → X) : Prop :=
  c 0 = x ∧ c (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y),
      dist (c s) (c t) = |s - t|

/-- Triangle comparison in the curvature -1 plane, using the hyperbolic law
of cosines for the two sides with common origin. -/
def IsCATMinusOne (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ a, IsSegment x y a) ∧
  ∀ (x y z : X) (a b : ℝ → X), IsSegment x y a → IsSegment x z b →
    ∃ k ∈ Set.Icc (-1 : ℝ) 1,
      Real.cosh (dist y z) =
        Real.cosh (dist x y) * Real.cosh (dist x z) -
          Real.sinh (dist x y) * Real.sinh (dist x z) * k ∧
      ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x z),
        Real.cosh (dist (a s) (b t)) ≤
          Real.cosh s * Real.cosh t - Real.sinh s * Real.sinh t * k

def Ray (X : Type*) [MetricSpace X] := {r : ℝ≥0 → X // Isometry r}

def Asymptotic {X : Type*} [MetricSpace X] (r s : Ray X) : Prop :=
  ∃ C : ℝ, ∀ t : ℝ≥0, dist (r.val t) (s.val t) ≤ C

def FixedRay {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
    (r : Ray X) : Prop :=
  ∀ g : Γ, ∃ C : ℝ, ∀ t : ℝ≥0, dist (r.val t) (g • r.val t) ≤ C

noncomputable def translationLength {Γ X : Type*} [Group Γ] [MetricSpace X]
    [MulAction Γ X] (g : Γ) : ℝ :=
  ⨅ x : X, dist x (g • x)

theorem main :
    ∀ (Γ X : Type*) [Group Γ] [MetricSpace X] [CompleteSpace X] [MulAction Γ X],
      IsCATMinusOne X →
      (∀ g : Γ, Isometry (fun x : X => g • x)) →
      (¬ ∃ r : Ray X, FixedRay (Γ := Γ) r ∧
        ∀ s : Ray X, FixedRay (Γ := Γ) s → Asymptotic r s) →
      ∀ p : X, ∃ (F : Finset Γ) (D : ℝ), 0 ≤ D ∧
        ∀ γ : Γ, ∃ f ∈ F, |dist p ((γ * f) • p) - translationLength (X := X) (γ * f)| ≤ D := by
  sorry

end OMA.S_mo_339981
