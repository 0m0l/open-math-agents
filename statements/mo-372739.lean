import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Which spaces admit a CW structure?

Source: https://mathoverflow.net/questions/372739 (Steve)
Credit: @samuelkahessay

We use the Hausdorff CW convention and address the classification up to
homeomorphism. A homeomorphism transports characteristic maps, so one may
ask for a CW structure on the given space itself.

The criterion tests the topology on compact subsets. It requires a partition
by Euclidean cells whose characteristic maps take the boundary into lower
dimensions, with no finiteness condition on these attaching maps. Instead,
each compact set must meet only finitely many open cells. We also
characterize the subclass that admits no simplicial realization.

For triangulations we use barycentric coordinates and the weak topology
on a possibly infinite simplicial complex. The realized supports are the
nonempty faces. Each face includes all barycentric vectors on it. Compactness
and continuous injective coordinates identify each closed face homeomorphically
with its standard simplex. The second test replaces the weak topology by a
condition on the supports occurring on each compact subset.
-/

namespace OMA.S_mo_372739

open Set Metric Topology

def CompactTest (X : Type) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, (∀ K : Set X, IsCompact K → IsClosed (A ∩ K)) → IsClosed A

def CompactCellDecomposition (X : Type) [TopologicalSpace X] : Prop :=
  CompactTest X ∧
  ∃ (I : ℕ → Type) (f : ∀ n, I n → PartialEquiv (Fin n → ℝ) X),
    (∀ n i, (f n i).source = ball 0 1) ∧
    (∀ n i, ContinuousOn (f n i) (closedBall 0 1)) ∧
    (∀ n i, ContinuousOn (f n i).symm (f n i).target) ∧
    (univ : Set (Σ n, I n)).PairwiseDisjoint (fun p => f p.1 p.2 '' ball 0 1) ∧
    (⋃ n, ⋃ i, f n i '' ball 0 1) = univ ∧
    (∀ n i, MapsTo (f n i) (sphere 0 1) (⋃ m < n, ⋃ j, f m j '' ball 0 1)) ∧
    ∀ K : Set X, IsCompact K →
      {p : Σ n, I n | (K ∩ (f p.1 p.2 '' ball 0 1)).Nonempty}.Finite

def Barycentric {V : Type} (w : V →₀ ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ w.sum (fun _ a => a) = 1

structure Coordinates (X V : Type) [TopologicalSpace X] where
  coord : X → V →₀ ℝ
  injective : Function.Injective coord
  continuous : ∀ v, Continuous (fun x => coord x v)
  normalized : ∀ x, Barycentric (coord x)
  full : ∀ x w, Barycentric w → w.support ⊆ (coord x).support → ∃ y, coord y = w
  compact : ∀ x, IsCompact {y | (coord y).support ⊆ (coord x).support}

def Triangulable (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (V : Type) (c : Coordinates X V), ∀ A : Set X,
    (∀ x, IsClosed (A ∩ {y | (c.coord y).support ⊆ (c.coord x).support})) → IsClosed A

def CompactTriangulation (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (V : Type) (c : Coordinates X V), ∀ K : Set X, IsCompact K →
    ((fun x => (c.coord x).support) '' K).Finite

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X],
      (Nonempty (CWComplex (univ : Set X)) ↔ CompactCellDecomposition X) ∧
      ((Nonempty (CWComplex (univ : Set X)) ∧ ¬ Triangulable X) ↔
        (CompactCellDecomposition X ∧ ¬ CompactTriangulation X)) := by
  sorry

end OMA.S_mo_372739
