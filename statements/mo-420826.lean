import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Constructions

/-!
# Seifert surfaces with smooth interior for tame topological knots

Ryan Budney, MathOverflow 420826
https://mathoverflow.net/questions/420826

A tame knot is given by a topologically embedded solid torus. The boundary
of the compact orientable surface must be the image of its core circle.
Smoothness is expressed by local ambient diffeomorphisms on the interior
of the surface. The surface uses topological charts at its boundary.

Formalized by Codex for Alienchisel.
-/

open scoped ContDiff
open Set Topology

namespace OMA.S_mo_420826

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Circle := Metric.sphere (0 : E 2) 1
abbrev Disk := Metric.closedBall (0 : E 2) 1
abbrev HalfPlane := EuclideanHalfSpace 2

def diskCenter : Disk := ⟨0, by simp⟩

abbrev Strip := Set.Icc (0 : ℝ) 1 × Set.Icc (-1 : ℝ) 1

/-- Glue the ends of the rectangle with a reversal in the second coordinate. -/
def mobiusGlue (x y : Strip) : Prop :=
  x.1.val = 0 ∧ y.1.val = 1 ∧ x.2.val = -y.2.val

abbrev MobiusBand := Quot mobiusGlue

/-- A surface is orientable exactly when it contains no embedded Möbius band. -/
def OrientableSurface (S : Set (E 3)) : Prop :=
  ¬ ∃ e : MobiusBand → S, IsEmbedding e

/-- The manifold boundary consists of points with first half-plane coordinate zero. -/
def surfaceBoundary {S : Set (E 3)} (atlas : ChartedSpace HalfPlane S) : Set S :=
  {x | ((atlas.chartAt x) x).val 0 = 0}

/-- A surface without boundary is smooth when ambient smooth charts straighten it to a plane. -/
def IsSmoothEmbeddedSurface (S : Set (E 3)) : Prop :=
  ∀ x ∈ S, ∃ φ : OpenPartialHomeomorph (E 3) (E 3),
    x ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (S ∩ φ.source) = {y : E 3 | y 2 = 0} ∩ φ.target

theorem main : ∀ e : Circle × Disk → E 3, IsEmbedding e →
    ∃ (S : Set (E 3)) (atlas : ChartedSpace HalfPlane S),
      IsCompact S ∧ OrientableSurface S ∧
        Subtype.val '' surfaceBoundary atlas = Set.range (fun z : Circle ↦ e (z, diskCenter)) ∧
        IsSmoothEmbeddedSurface (Subtype.val '' (surfaceBoundary atlas)ᶜ) := by
  sorry

end OMA.S_mo_420826
