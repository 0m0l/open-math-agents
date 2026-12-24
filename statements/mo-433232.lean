import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval

/-!
# The bigon criterion for two surfaces in a three-manifold

Sprotte, MathOverflow 433232, first case
https://mathoverflow.net/questions/433232

This states the proposed criterion for locally flat surfaces in the topological
category. In local coordinates at each intersection the surfaces are two distinct
coordinate planes. The intersection count is the number of connected components,
as clarified by the author, and isotopies start at the identity.

Jonny Evans gives a counterexample in the discussion: a sphere meeting the neck
of a genus-two surface in an essential separating circle.

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_433232

universe u

abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Type u} [TopologicalSpace M]

def InCoordinatePlane (e : OpenPartialHomeomorph M E) (F : Set M) (i : Fin 3) : Prop :=
  ∀ y ∈ e.source, y ∈ F ↔ e y i = 0

def LocallyFlatSurface (F : Set M) : Prop :=
  ∀ x ∈ F, ∃ e : OpenPartialHomeomorph M E, x ∈ e.source ∧ InCoordinatePlane e F 0

def Transverse (F G : Set M) : Prop :=
  ∀ x ∈ F ∩ G, ∃ e : OpenPartialHomeomorph M E,
    x ∈ e.source ∧ InCoordinatePlane e F 0 ∧ InCoordinatePlane e G 1

noncomputable def intersectionCount (F G : Set M) : ENat :=
  ENat.card (ConnectedComponents ↥(F ∩ G))

/-- The endpoint is transverse and has fewer intersection curves. -/
def CanReduceIntersections (F G : Set M) : Prop :=
  ∃ H : unitInterval → M ≃ₜ M,
    H 0 = Homeomorph.refl M ∧
      Continuous (fun p : unitInterval × M ↦ H p.1 p.2) ∧
      Continuous (fun p : unitInterval × M ↦ (H p.1).symm p.2) ∧
      Transverse (H 1 '' F) G ∧ intersectionCount (H 1 '' F) G < intersectionCount F G

abbrev Ball := ↥(Metric.closedBall (0 : E) 1)

def HasBigon (F G : Set M) : Prop :=
  ∃ b : Ball → M, Topology.IsEmbedding b ∧
    Disjoint (b '' {x : Ball | (x : E) ∈ Metric.ball (0 : E) 1}) (F ∪ G) ∧
    b '' {x : Ball | (x : E) ∈ Metric.sphere (0 : E) 1 ∧ 0 ≤ (x : E) 0} ⊆ F ∧
    b '' {x : Ball | (x : E) ∈ Metric.sphere (0 : E) 1 ∧ (x : E) 0 ≤ 0} ⊆ G

theorem main : ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] (F G : Set M),
    LocallyFlatSurface F → LocallyFlatSurface G → Transverse F G →
      CanReduceIntersections F G → HasBigon F G := by
  sorry

end OMA.S_mo_433232
