import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A finite search for shared-size rectangular stock

Source: https://mathoverflow.net/questions/126672

Consider a finite demand list of positive-size, axis-aligned rectangles. A
packing assigns each piece to a physical sheet. Several sheets can share one
size type; the number of allowed types is fixed. Each piece's chosen orientation
is reflected in its width and height.

For every feasible packing there is another with the same assignments and
orientations whose sheet dimensions are no larger. Each coordinate is a subset
sum of oriented lengths on its axis. Each type dimension is a subset sum or its
specified lower bound, including when the type is unused. Thus, for any cost
nondecreasing in all sheet dimensions, one can find a global optimum by finite
search over these grids and the finite choices of assignments and orientations.
The theorem states the finite search for each fixed assignment and orientation.

Huang and Korf, "Optimal Rectangle Packing: An Absolute Placement Approach"
(https://arxiv.org/abs/1402.0557), use subset sums for a single enclosing box.
Here the dimensions are simultaneously shared across sheets of the same type.
-/

namespace OMA.S_mo_126672

open scoped BigOperators

structure Packing (Item TypeIndex : Type*) where
  x : Item → ℝ
  y : Item → ℝ
  width : TypeIndex → ℝ
  height : TypeIndex → ℝ

def Feasible {Item Sheet TypeIndex : Type*}
    (sheet : Item → Sheet) (kind : Sheet → TypeIndex)
    (w h : Item → ℝ) (minW maxW minH maxH : TypeIndex → ℝ)
    (p : Packing Item TypeIndex) : Prop :=
  (∀ t, minW t ≤ p.width t ∧ p.width t ≤ maxW t ∧
    minH t ≤ p.height t ∧ p.height t ≤ maxH t) ∧
  (∀ i, 0 ≤ p.x i ∧ 0 ≤ p.y i ∧ p.x i + w i ≤ p.width (kind (sheet i)) ∧
    p.y i + h i ≤ p.height (kind (sheet i))) ∧
  (∀ i j, i ≠ j → sheet i = sheet j →
    p.x i + w i ≤ p.x j ∨ p.x j + w j ≤ p.x i ∨
    p.y i + h i ≤ p.y j ∨ p.y j + h j ≤ p.y i)

noncomputable def subsetSums {Item : Type*} [Fintype Item] (w : Item → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset Item).powerset.image (fun s => ∑ i ∈ s, w i)

noncomputable def OnGrid {Item TypeIndex : Type*} [Fintype Item]
    (w h : Item → ℝ) (minW minH : TypeIndex → ℝ) (p : Packing Item TypeIndex) : Prop := by
  classical
  exact (∀ i, p.x i ∈ subsetSums w ∧ p.y i ∈ subsetSums h) ∧
    (∀ t, p.width t ∈ insert (minW t) (subsetSums w) ∧
      p.height t ∈ insert (minH t) (subsetSums h))

theorem main :
    ∀ {Item Sheet TypeIndex : Type*} [Fintype Item] [Fintype TypeIndex]
      (sheet : Item → Sheet) (kind : Sheet → TypeIndex)
      (w h : Item → ℝ) (minW maxW minH maxH : TypeIndex → ℝ),
      (∀ i, 0 < w i) → (∀ i, 0 < h i) →
      (∀ p : Packing Item TypeIndex,
        Feasible sheet kind w h minW maxW minH maxH p →
        ∃ q : Packing Item TypeIndex, Feasible sheet kind w h minW maxW minH maxH q ∧
          OnGrid w h minW minH q ∧
          (∀ i, q.x i ≤ p.x i ∧ q.y i ≤ p.y i) ∧
          (∀ t, q.width t ≤ p.width t ∧ q.height t ≤ p.height t)) ∧
      (∀ cost : (TypeIndex → ℝ) → (TypeIndex → ℝ) → ℝ,
        (∀ W W' H H' : TypeIndex → ℝ, W ≤ W' → H ≤ H' → cost W H ≤ cost W' H') →
        (∃ p : Packing Item TypeIndex, Feasible sheet kind w h minW maxW minH maxH p) →
        ∃ q : Packing Item TypeIndex, Feasible sheet kind w h minW maxW minH maxH q ∧
          OnGrid w h minW minH q ∧
          ∀ p : Packing Item TypeIndex, Feasible sheet kind w h minW maxW minH maxH p →
            cost q.width q.height ≤ cost p.width p.height) := by
  sorry

end OMA.S_mo_126672
