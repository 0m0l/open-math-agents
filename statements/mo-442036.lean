import Mathlib

/-!
# Intersection of Stein opens admits a Stein neighborhood basis?
Source: https://mathoverflow.net/questions/442036

The question asks whether a compact subset of a Stein manifold has a Stein open
neighborhood basis exactly when it is a decreasing countable intersection of Stein
opens, and exactly when it is an arbitrary intersection of Stein opens.

All three conditions are equivalent. An analytic polyhedron around the compact set
inside each Stein open permits the use of a finite subcover once its closure is
taken, and a finite intersection of Stein opens is Stein.

The definition uses holomorphic convexity, holomorphic separation, and local
coordinates supplied by holomorphic functions on the whole open set. The hull is
closed relative to the open set, so its compactness there is expressed by a compact
ambient closure contained in the open set. Complex manifold differentiability
on an open set is holomorphy. The metric supplies the compatible manifold topology.
The comments discuss pseudoconvexity and shrinking but leave the equivalence open.
-/

namespace OMA.S_mo_442036

open Set
open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

def HolomorphicHull (U K : Set M) : Set M :=
  {x ∈ U | ∀ (f : M → ℂ), MDifferentiableOn (𝓘(ℂ, E)) (𝓘(ℂ)) f U →
    ∀ b : ℝ, (∀ y ∈ K, ‖f y‖ ≤ b) → ‖f x‖ ≤ b}

def IsSteinOpen (U : Set M) : Prop :=
  IsOpen U ∧
  (∀ K ⊆ U, IsCompact K →
    IsCompact (closure (HolomorphicHull (E := E) U K)) ∧
    closure (HolomorphicHull (E := E) U K) ⊆ U) ∧
  (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ f : M → ℂ,
    MDifferentiableOn (𝓘(ℂ, E)) (𝓘(ℂ)) f U ∧ f x ≠ f y) ∧
  ∀ x ∈ U, ∃ (g : M → E) (e : OpenPartialHomeomorph M E),
    MDifferentiableOn (𝓘(ℂ, E)) (𝓘(ℂ, E)) g U ∧
    e.MDifferentiable (𝓘(ℂ, E)) (𝓘(ℂ, E)) ∧
    x ∈ e.source ∧ EqOn g e (e.source ∩ U)

def SteinNeighborhoodBasis (K : Set M) : Prop :=
  ∀ V : Set M, IsOpen V → K ⊆ V →
    ∃ U, IsSteinOpen (E := E) U ∧ K ⊆ U ∧ U ⊆ V

def SteinSequenceIntersection (K : Set M) : Prop :=
  ∃ V : ℕ → Set M, Antitone V ∧ (∀ j, IsSteinOpen (E := E) (V j)) ∧ K = ⋂ j, V j

def SteinFamilyIntersection (K : Set M) : Prop :=
  ∃ V : Set (Set M), (∀ U ∈ V, IsSteinOpen (E := E) U) ∧ K = ⋂₀ V

theorem main :
    ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [MetricSpace M] [SecondCountableTopology M] [ChartedSpace E M]
      [IsManifold (𝓘(ℂ, E)) ω M] (_ : IsSteinOpen (E := E) (univ : Set M))
      (K : Set M) (_ : IsCompact K),
      (SteinNeighborhoodBasis (E := E) K ↔ SteinSequenceIntersection (E := E) K) ∧
      (SteinSequenceIntersection (E := E) K ↔ SteinFamilyIntersection (E := E) K) := by
  sorry

end OMA.S_mo_442036
