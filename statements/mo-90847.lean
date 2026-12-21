import Mathlib

/-!
# Geodesics for a Cone Metric

Source: https://mathoverflow.net/questions/90847/geodesics-for-a-cone-metric

The MathOverflow question asks whether every homotopy class of curves on the
complement of the zeros and poles of a meromorphic differential contains a unique
geodesic. The answer is no. Robert Kucharczyk gives the counterexample below
at https://mathoverflow.net/a/90854.

Take the complex plane with the differential `z dz`, whose coefficient is
holomorphic everywhere and vanishes only at the origin. The punctured plane
contains a path from `1` to `I`, but no geodesic joining them. In particular
the endpoint-fixed homotopy class of that path has no geodesic. For the
free-homotopy interpretation, the loop going once around the origin also has
no geodesic representative.

The developing map `z ↦ z² / 2` gives a local coordinate at each point of the
punctured plane. Its differential multiplies each tangent norm by `‖z‖`,
so it writes the length element `|z| |dz|` as Euclidean length. The geodesic
predicate uses the standard local isometry condition in these flat charts,
with constant speed on the parameter interval `[0, 1]` and speed zero
allowed for constant paths. In a flat chart this is the condition for a
constant-speed locally length-minimizing curve. For a loop, `loopPath` makes
one traversal of its circle parameter. A closed geodesic must satisfy the
path condition on that traversal. The theorem answers the existence-and-
uniqueness question on the punctured surface under both interpretations.
The answers also say what is true instead. On the completed surface, with
geodesics allowed through the cone points, existence holds when the surface
is complete. Uniqueness holds because the metric is locally CAT(0) (Strebel,
*Quadratic Differentials*). Those positive statements are not formalized here.
-/

namespace OMA.S_mo_90847

open Set
open scoped unitInterval

def coefficient : ℂ → ℂ := id

abbrev PuncturedPlane := {z : ℂ // coefficient z ≠ 0}

def onePoint : PuncturedPlane := ⟨1, by simp [coefficient]⟩

def iPoint : PuncturedPlane := ⟨Complex.I, by simp [coefficient, Complex.I_ne_zero]⟩

noncomputable def develop (z : ℂ) : ℂ := z ^ 2 / 2

/-- The developed curve locally preserves distances up to its constant speed. -/
def IsGeodesic {x y : PuncturedPlane} (p : Path x y) : Prop :=
  ∃ speed : ℝ, 0 ≤ speed ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0,
      ∀ a ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t ε,
      ∀ b ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t ε,
        dist (develop (p.extend a).val) (develop (p.extend b).val) = speed * dist a b

/-- The one-turn parametrization of the circle, based at `1`. -/
noncomputable def turn : C(I, Circle) :=
  ⟨fun t => Circle.exp (2 * Real.pi * t.val), by fun_prop⟩

/-- View a free loop as one closed path, starting at the image of `1`. -/
noncomputable def loopPath (γ : C(Circle, PuncturedPlane)) : Path (γ 1) (γ 1) where
  toContinuousMap := γ.comp turn
  source' := by simp [turn]
  target' := by simp [turn]

theorem main :
    (∀ z : ℂ, AnalyticAt ℂ coefficient z) ∧
    (∀ z : ℂ, HasDerivAt develop (coefficient z) z) ∧
    (∀ z v : ℂ, ‖(fderiv ℂ develop z) v‖ = ‖coefficient z‖ * ‖v‖) ∧
    (∀ z : PuncturedPlane, ∃ e : OpenPartialHomeomorph ℂ ℂ,
      z.val ∈ e.source ∧ e.source ⊆ {w | coefficient w ≠ 0} ∧
        (e : ℂ → ℂ) = develop) ∧
    Nonempty (Path onePoint iPoint) ∧
    (∀ p : Path onePoint iPoint, ¬ IsGeodesic p) ∧
    ∃ γ : C(Circle, PuncturedPlane), ∀ δ : C(Circle, PuncturedPlane),
      γ.Homotopic δ → ¬ IsGeodesic (loopPath δ) := by
  sorry

end OMA.S_mo_90847
