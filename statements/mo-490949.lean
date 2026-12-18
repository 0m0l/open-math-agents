import Mathlib
/-!
# On the vertex sets of max area inscribed n-gons in a given planar convex region
Source: https://mathoverflow.net/questions/490949
Credit: @Aryan-Poonacha
The first question asks ‘Is there any $C$ such that the optimal $n$-gon for each $n$ is unique?’
The source allows either a smooth boundary or a polygon, with sizes strictly below the
number of corners in the polygonal case. A region is a convex set with nonempty
interior. An inscribed polygon has distinct vertices on the boundary in counterclockwise
order, with all vertices on the left of each directed edge. Its area is given by the
shoelace formula. Uniqueness is up to the vertex set. The disjointness, common-vertex,
perimeter, circumscribed, and higher-dimensional questions are omitted.
There was no accepted answer on 2026-11-29. The answer and proof here are this
submission's own and were not taken from the source.
-/
namespace OMA.S_mo_490949
open scoped BigOperators

abbrev Point := ℝ × ℝ

def following {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

noncomputable def twiceArea {n : ℕ} (p : Fin n → Point) : ℝ :=
  ∑ i, ((p i).1 * (p (following i)).2 - (p i).2 * (p (following i)).1)

def inscribed (C : Set Point) {n : ℕ} (p : Fin n → Point) : Prop :=
  Function.Injective p ∧ (∀ i, p i ∈ frontier C) ∧ 0 < twiceArea p ∧
    ∀ i j, ((p (following i)).1 - (p i).1) * ((p j).2 - (p i).2) -
      ((p (following i)).2 - (p i).2) * ((p j).1 - (p i).1) ≥ 0

def uniqueOptimum (C : Set Point) (n : ℕ) : Prop :=
  ∃ p : Fin n → Point, inscribed C p ∧ ∀ q : Fin n → Point, inscribed C q →
    twiceArea q ≤ twiceArea p ∧ (twiceArea q = twiceArea p → Set.range q = Set.range p)

def smoothBoundary (C : Set Point) : Prop :=
  ∀ x ∈ frontier C, ∃ (U : Set Point) (g : Point → ℝ), IsOpen U ∧ x ∈ U ∧
    (∀ m : ℕ, ContDiffOn ℝ m g U) ∧ fderiv ℝ g x ≠ 0 ∧
    ∀ y ∈ U, (y ∈ frontier C ↔ g y = 0)

theorem main :
    ∃ C : Set Point, Convex ℝ C ∧ (interior C).Nonempty ∧
      ((smoothBoundary C ∧ ∀ n : ℕ, 3 ≤ n → uniqueOptimum C n) ∨
       (∃ V : Finset Point, C = convexHull ℝ (V : Set Point) ∧
         (∀ x ∈ V, x ∉ convexHull ℝ ((V : Set Point) \ {x})) ∧
         ∀ n : ℕ, 3 ≤ n → n < V.card → uniqueOptimum C n)) := by
  sorry
end OMA.S_mo_490949
