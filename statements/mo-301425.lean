import Mathlib

/-!
# Jacobian bounds for the relative lengths of two paths

Source: https://mathoverflow.net/questions/301425 (PtH)
Credit: @saphitv

The question asks for sufficient conditions. We take a convex planar region
and a continuously varying derivative on it. If every tangent vector is
stretched by a factor between positive constants a and b, the ratio of the
lengths of any two continuous rectifiable paths changes by a factor between
a/b and b/a, provided the denominator path has positive length. This covers
polygonal paths in a rectangle. On a compact region the stretch bounds follow
from injectivity of the derivative at each point. Two unit coordinate segments
and a linear map in the plane attain both extremes.
-/

namespace OMA.S_mo_301425

abbrev timeInterval := Set.Icc (0 : ℝ) 1

/-- Arc length on the unit interval, measured by total variation. -/
noncomputable def arcLength {E : Type*} [PseudoMetricSpace E] (p : ℝ → E) : ℝ :=
  (eVariationOn p timeInterval).toReal

def CurveIn {E : Type*} [PseudoMetricSpace E] (M : Set E) (p : ℝ → E) : Prop :=
  ContinuousOn p timeInterval ∧ Set.MapsTo p timeInterval M ∧ BoundedVariationOn p timeInterval

/-- Two-sided length control for each curve, and the resulting relative-length
bounds for a pair. Only the denominator path must have positive length. -/
def ControlsLengths {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (M : Set E) (f : E → F) (a b : ℝ) : Prop :=
  (∀ p, CurveIn M p → BoundedVariationOn (f ∘ p) timeInterval ∧
    a * arcLength p ≤ arcLength (f ∘ p) ∧ arcLength (f ∘ p) ≤ b * arcLength p) ∧
  (∀ p q, CurveIn M p → CurveIn M q → 0 < arcLength q →
    0 < arcLength (f ∘ q) ∧
    (a / b) * (arcLength p / arcLength q) ≤ arcLength (f ∘ p) / arcLength (f ∘ q) ∧
    arcLength (f ∘ p) / arcLength (f ∘ q) ≤ (b / a) * (arcLength p / arcLength q))

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit segment in the indicated coordinate direction of the plane. -/
noncomputable def axisSegment (i : Fin 2) (t : ℝ) : Eucl 2 := t • PiLp.single 2 i (1 : ℝ)

/-- The two unit coordinate segments realize the two extreme stretches. -/
def AttainsBounds (a b : ℝ) : Prop :=
  ∃ T : Eucl 2 →L[ℝ] Eucl 2,
    (∀ v, a * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ b * ‖v‖) ∧
    CurveIn Set.univ (axisSegment 0) ∧ CurveIn Set.univ (axisSegment 1) ∧
    arcLength (axisSegment 0) = 1 ∧ arcLength (axisSegment 1) = 1 ∧
    arcLength (T ∘ axisSegment 0) = b ∧ arcLength (T ∘ axisSegment 1) = a

theorem main :
    (∀ (n : ℕ) (M : Set (Eucl 2)) (f : Eucl 2 → Eucl n) (J : Eucl 2 → Eucl 2 →L[ℝ] Eucl n),
      Convex ℝ M → (∀ x ∈ M, HasFDerivWithinAt f (J x) M x) → ContinuousOn J M →
      (∀ a b : ℝ, 0 < a → 0 < b →
        (∀ x ∈ M, ∀ v, a * ‖v‖ ≤ ‖J x v‖ ∧ ‖J x v‖ ≤ b * ‖v‖) → ControlsLengths M f a b) ∧
      (IsCompact M → (∀ x ∈ M, Function.Injective (J x)) →
        ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ControlsLengths M f a b)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → AttainsBounds a b) := by
  sorry

end OMA.S_mo_301425
