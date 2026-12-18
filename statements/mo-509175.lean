import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

open Set Topology
open scoped BigOperators

namespace OMA.S_mo_509175

/-!
# Topology of the vertex charts on the boundary of a simplex

Source: https://mathoverflow.net/questions/509175/

This answers the final, independent question about recovering the ordinary
topology of the simplex boundary from the proposed vertex charts. The
coordinates are nonnegative and at least one coordinate is zero. At the vertex
with omitted coordinate `none`, the positive omitted coordinate equals
`1 - ∑ i, x i`, so the actual chart target has `∑ i, x i < 1`. All vertices
are covered by this calculation after relabeling, and the charts recover the
ordinary topology since the vertex chart domains form an open cover.
We also compare the proposed face-generated topology with this usual chart
topology, retaining every zero-coordinate stratum, including the junctions.
-/

def orthantBoundary (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0}

def chartTarget (n : ℕ) : Set (Fin n → ℝ) :=
  {x | x ∈ orthantBoundary n ∧ (∑ i, x i) < 1}

def vertexChart (n : ℕ) : Set (Option (Fin n) → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ (∑ j, y j) = 1 ∧
    (∃ j, y j = 0) ∧ 0 < y none}

/-- On any subspace of the model, the face-generated topology uses the
intersection of an individual face with an ordinary open set as a subbasic open. -/
abbrev faceGenerated {n : ℕ} (S : Set (Fin n → ℝ)) : TopologicalSpace S :=
  TopologicalSpace.generateFrom
    {A | ∃ (i : Fin n) (U : Set (Fin n → ℝ)), IsOpen U ∧
      A = {x : S | x.val i = 0 ∧ x.val ∈ U}}

/-- Points having precisely the indexed zero coordinates. -/
def zeroStratum {n : ℕ} (S : Set (Fin n → ℝ)) (I : Set (Fin n)) : Set S :=
  {x | ∀ i, x.val i = 0 ↔ i ∈ I}

def simplexBoundary (n : ℕ) : Set (Option (Fin n) → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ (∑ j, y j) = 1 ∧ ∃ j, y j = 0}

def chartDomain (n : ℕ) (j : Option (Fin n)) : Set (simplexBoundary n) :=
  {y | 0 < y.val j}

theorem main :
    ∀ (n : ℕ),
      (∃ e : vertexChart n ≃ₜ chartTarget n,
        ∀ (y : vertexChart n) (i : Fin n), (e y).val i = y.val (some i)) ∧
      (∀ (S : Set (Fin n → ℝ)), S ⊆ orthantBoundary n →
        ∀ I : Set (Fin n), @IsClopen S (faceGenerated S) (zeroStratum S I)) ∧
      (2 ≤ n → faceGenerated (chartTarget n) ≠ (inferInstance : TopologicalSpace (chartTarget n))) ∧
      (∀ U : Set (simplexBoundary n), IsOpen U ↔ ∀ j, IsOpen (U ∩ chartDomain n j))
    := by
  sorry

end OMA.S_mo_509175
