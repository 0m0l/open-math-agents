import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.UnitInterval

open Set

namespace OMA.S_mo_401520

abbrev Coord (n : ℕ) := (Fin n → ℝ)
abbrev Disk (n : ℕ) := Metric.closedBall (0 : Coord n) 1
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Coord n) 1

def bdry {n : ℕ} (x : Sphere n) : Disk n :=
  ⟨x.val, Metric.mem_closedBall.mpr (le_of_eq (Metric.mem_sphere.mp x.property))⟩

abbrev InteriorDisk (n : ℕ) := {p : Disk n // dist p.val 0 < 1}

/-- The finite presentation uses characteristic maps of individual cells.
Each boundary lands in lower-dimensional cells, and the disjoint sum of
closed disks gives the weak topology of the complex. -/
structure FiniteCW (X : Type) [TopologicalSpace X] where
  hausdorff : T2Space X
  count : ℕ → ℕ
  eventuallyZero : ∃ N, ∀ n ≥ N, count n = 0
  cell : ∀ n, Fin (count n) → Disk n → X
  cellEmbedding : ∀ n i, Topology.IsEmbedding
    (fun p : InteriorDisk n => cell n i p.val)
  disjoint : Pairwise (fun (a b : Σ n, Fin (count n)) =>
    Disjoint (range (fun p : InteriorDisk a.1 => cell a.1 a.2 p.val))
      (range (fun p : InteriorDisk b.1 => cell b.1 b.2 p.val)))
  cover : ∀ x : X, ∃ (n : ℕ) (i : Fin (count n)) (p : InteriorDisk n), cell n i p.val = x
  attaching : ∀ n i (p : Sphere n),
    ∃ m < n, ∃ (j : Fin (count m)) (q : InteriorDisk m), cell n i (bdry p) = cell m j q.val
  weakTopology : Topology.IsQuotientMap
    (fun p : Σ n, Fin (count n) × Disk n => cell p.1 p.2.1 p.2.2)

/-- Path connectedness and nullity of every homotopy group in dimensions
1 through k, expressed by extension of sphere maps across closed balls. -/
def ConnectedThrough (k : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧
    ∀ d : ℕ, 1 ≤ d → d ≤ k →
      ∀ f : C(Sphere (d + 1), X), ∃ F : C(Disk (d + 1), X),
        ∀ x, F (bdry x) = f x

/-- Homotopy lifting against D^n × {0} ↪ D^n × I for every n. -/
def SerreFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) : Prop :=
  ∀ n : ℕ, ∀ f : C(Disk n, E), ∀ H : C(Disk n × unitInterval, B),
    (∀ x, H (x, 0) = p (f x)) →
    ∃ L : C(Disk n × unitInterval, E),
      (∀ x, L (x, 0) = f x) ∧ ∀ xt, p (L xt) = H xt

/-- MO 401520: a finite CW fiber can have first nonzero homotopy group
in a dimension other than the three Hopf-fibration dimensions, even
though the total space is connected through that dimension. -/
theorem main :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B)
      (p : C(E, B)) (b : B) (j : ℕ),
      1 ≤ j ∧ j ≠ 1 ∧ j ≠ 3 ∧ j ≠ 7 ∧ SerreFibration p ∧
      Nonempty (FiniteCW {x : E // p x = b}) ∧
      ConnectedThrough (j - 1) {x : E // p x = b} ∧
      ¬ ConnectedThrough j {x : E // p x = b} ∧
      ConnectedThrough j E := by
  sorry

end OMA.S_mo_401520
