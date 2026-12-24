import Mathlib

/-!
# Differentiability of a map to the free loop space

Source: https://mathoverflow.net/questions/228645
Circle parametrization and critical locus: https://arxiv.org/html/1406.3107#S7.SS1

For the round unit sphere Sⁿ, n ≥ 1, let Y₁ consist of triples (x,v,y), where (x,v)
is a unit tangent vector and y is on the equator perpendicular to v. The map sends
(x,v,y) to the circle starting at x in direction v, passing perpendicularly through
the equator at y, with constant speed and period one. At x = y it is constant.
The map is a smooth embedding near the inverse image of the first positive critical
manifold K, and maps that inverse image diffeomorphically onto K.

The circle has center (x+y)/2 and radius vector (x-y)/2 at time zero. The second
radius vector is the radius times v. We use the explicit description of K in the
source: the unit-speed great circles rescaled to period one. We use graph
coordinates for H¹, with the continuous path and its L² derivative as coordinates.
Smooth maps and their inverses on the relevant submanifolds are given by smooth
extensions in these ambient coordinates. The smooth left inverse also splits
the differential of the embedding.
-/

namespace OMA.S_mo_228645

open MeasureTheory Set
open scoped unitInterval InnerProductSpace ContDiff

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Triple (n : ℕ) := E n × E n × E n
abbrev Graph (n : ℕ) := C(I, E n) × Lp (E n) 2 (volume : Measure I)

def domain (n : ℕ) : Set (Triple n) :=
  {p | ‖p.1‖ = 1 ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1 ∧
    ⟪p.1, p.2.1⟫_ℝ = 0 ∧ ⟪p.2.2, p.2.1⟫_ℝ = 0}

/-- The derivative coordinate is identified by the fundamental theorem for
absolutely continuous functions on the unit interval. -/
def freeLoops (n : ℕ) : Set (Graph n) :=
  {z | z.1 0 = z.1 1 ∧ (∀ t : I, ‖z.1 t‖ = 1) ∧
    ∀ t : I, z.1 t - z.1 0 = ∫ u in {u : I | (u : ℝ) ∈ Ioc 0 (t : ℝ)}, z.2 u}

def midpoint {n : ℕ} (x y : E n) : E n := (1 / 2 : ℝ) • (x + y)
def halfDiff {n : ℕ} (x y : E n) : E n := (1 / 2 : ℝ) • (x - y)

def angle (t : ℝ) : ℝ := (2 * Real.pi) * t

def wave {n : ℕ} (c a b : E n) (t : ℝ) : E n :=
  c + Real.cos (angle t) • a + Real.sin (angle t) • b

def velocity {n : ℕ} (a b : E n) (t : ℝ) : E n :=
  (-(2 * Real.pi) * Real.sin (angle t)) • a + ((2 * Real.pi) * Real.cos (angle t)) • b

def harmonic {n : ℕ} (c a b : E n) : Graph n :=
  (⟨fun t => wave c a b t, by unfold wave angle; fun_prop⟩,
    (ContinuousMap.toLp 2 (volume : Measure I) ℝ)
      ⟨fun t => velocity a b t, by unfold velocity angle; fun_prop⟩)

def circle {n : ℕ} (p : Triple n) : Graph n :=
  harmonic (midpoint p.1 p.2.2) (halfDiff p.1 p.2.2) (‖halfDiff p.1 p.2.2‖ • p.2.1)

def critical (n : ℕ) : Set (Graph n) :=
  {z | ∃ x v : E n, ‖x‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪x, v⟫_ℝ = 0 ∧ z = harmonic 0 x v}

theorem main : ∀ (n : ℕ), 0 < n →
    MapsTo circle (domain n) (freeLoops n) ∧
      ∃ (U : Set (Triple n)) (V : Set (Graph n)) (recover : Graph n → Triple n),
        IsOpen U ∧ IsOpen V ∧ domain n ∩ circle ⁻¹' critical n ⊆ U ∧
        MapsTo circle (domain n ∩ U) V ∧
        ContDiffOn ℝ ∞ circle U ∧ ContDiffOn ℝ ∞ recover V ∧
        LeftInvOn recover circle (domain n ∩ U) ∧
        Topology.IsEmbedding (fun p : (domain n ∩ U : Set (Triple n)) => circle p.val) ∧
        BijOn circle (domain n ∩ circle ⁻¹' critical n) (critical n) := by
  sorry

end

end OMA.S_mo_228645
