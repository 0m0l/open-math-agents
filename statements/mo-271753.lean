import Mathlib

/-!
# Is there a Handle Approximation theorem?

Credit: @evnsnclr
-/

namespace OMA.S_mo_271753

open Set Topology

universe u v

abbrev Disk (n : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

structure Handle (n : ℕ) (X : Type u) [TopologicalSpace X] where
  index : ℕ
  index_le : index ≤ n
  embed : (Disk index × Disk (n - index)) → X
  isEmbedding : IsEmbedding embed

def Handle.body {n : ℕ} {X : Type u} [TopologicalSpace X] (h : Handle n X) : Set X :=
  range h.embed

def Handle.attachingFace {n : ℕ} {X : Type u} [TopologicalSpace X]
    (h : Handle n X) : Set X :=
  h.embed '' {p | p.1.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin h.index)) 1}

def HasManifoldCharts (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  match n with
  | 0 => Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 0)) X)
  | k + 1 => Nonempty (ChartedSpace (EuclideanHalfSpace (k + 1)) X)

def handlePrefix {n count : ℕ} {X : Type u} [TopologicalSpace X]
    (h : Fin count → Handle n X) (j : ℕ) : Set X :=
  ⋃ a : Fin count, ⋃ (_ : a.val < j), (h a).body

structure HandleDecomposition (n : ℕ) (X : Type u) [TopologicalSpace X] where
  count : ℕ
  handle : Fin count → Handle n X
  charts : ∀ j ≤ count, HasManifoldCharts n (handlePrefix handle j)
  attaches : ∀ j, (handle j).body ∩ handlePrefix handle j.val = (handle j).attachingFace
  covers : handlePrefix handle count = univ

def HandleDecomposition.stage {n : ℕ} {X : Type u} [TopologicalSpace X]
    (D : HandleDecomposition n X) (i : ℕ) : Set X :=
  ⋃ j : Fin D.count, ⋃ (_ : (D.handle j).index ≤ i), (D.handle j).body

/--
MathOverflow question by user101010, https://mathoverflow.net/questions/271753.
The first question takes the two handle decompositions as given. Every continuous map from
the first manifold to the second is homotopic to a map sending each index filtration stage
into the corresponding stage in the target.

The displayed finite unions from index zero to the ambient dimensions specify finite,
absolute decompositions. The sentence giving the manifolds together with their handle
decompositions fixes the attachment sequence, which may place a lower-index handle
after a higher-index handle.
Each handle is an embedded closed disk product whose intersection with the preceding union
is exactly its attaching face, using the topological handle convention in
https://encyclopediaofmath.org/wiki/Handle_theory. The successive unions have manifold
charts with boundary allowed.
The sentence defining the stages as unions of handles of index at most i uses whole
handles and gives a condition for every natural i, including indices above either dimension.
The optional smoothness in the sentences introducing the manifolds and the map permits
the topological reading.
Manifolds are Hausdorff and second countable, with boundary allowed, and homotopies are
continuous. Compactness follows from the finite handle cover.

Not stated here: Allowing replacement decompositions is the separate second question.
The degree suggestion in the final paragraph is a proposed search for a counterexample.

Controls used exact rational samples of a circle with two arcs as its 0- and 1-handles.
The sampled overlap was the pair of attaching endpoints, and the two arcs covered the
sampled circle. For the lift t ↦ 2t, interpolation to t ↦ (8/3) max(0, t - 1/4)
preserved the endpoint difference two and sent the sampled 0-handle to zero at the end.
For the 0- and 3-handle decomposition of the 3-sphere into hemispheres, floating-point
samples checked that the normalized map (z, w) ↦ (z², w) preserves unit norm, the sign
of the real part of w, and the equator.
-/
theorem main :
    ∀ {n m : ℕ} {M : Type u} {N : Type v}
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      (D : HandleDecomposition n M) (E : HandleDecomposition m N) (f : C(M, N)),
      ∃ g : C(M, N), ContinuousMap.Homotopic f g ∧
        ∀ i : ℕ, MapsTo g (D.stage i) (E.stage i) := by
  sorry

end OMA.S_mo_271753
