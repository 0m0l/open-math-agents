import Mathlib.CategoryTheory.Sites.Coverage
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Topology.PartitionOfUnity

/-!
# Numerable covers from the point of view of Grothendieck topologies

Source: https://mathoverflow.net/questions/116956

The question observes that numerable open covers define a Grothendieck topology on a
topological space, and in the comments the author clarifies the definition: a family of
open subsets of an open set `U ⊆ X` is a numerable covering if it admits a subordinate
continuous partition of unity on `U`, forming a coverage on the category `Opens X` whose
generated Grothendieck topology is contained in the usual open-cover Grothendieck topology
and coincides with it whenever `X` is Hausdorff and every open subset of `X` is paracompact.
-/

open CategoryTheory TopologicalSpace

namespace OMA.S_mo_116956

/-- A presieve `R` on an open set `U` of `X` is numerable if there is a continuous partition of
unity on `U` (indexed by some `ι : Type`) such that the closure of the support of each function
is contained in some open subset `V ⊆ U` appearing in `R`. -/
def IsNumerablePresieve {X : Type} [TopologicalSpace X] {U : Opens X}
    (R : Presieve U) : Prop :=
  ∃ (ι : Type) (f : PartitionOfUnity ι U),
    ∀ i : ι, ∃ (V : Opens X) (g : V ⟶ U), R g ∧
      tsupport (f i) ⊆ {x : U | (x : X) ∈ V}

/-- Numerable presieves form a coverage on `Opens X` whose associated Grothendieck topology
is contained in `Opens.grothendieckTopology X`, and equals it whenever `X` is Hausdorff and
every open subset of `X` is paracompact. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X],
      ∃ K : Coverage (Opens X),
        (∀ (U : Opens X) (R : Presieve U), R ∈ K U ↔ IsNumerablePresieve R) ∧
        K.toGrothendieck ≤ Opens.grothendieckTopology X ∧
        (T2Space X → (∀ U : Opens X, ParacompactSpace U) →
          K.toGrothendieck = Opens.grothendieckTopology X) := by
  sorry

end OMA.S_mo_116956
