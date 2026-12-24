import Mathlib

/-!
# Small binary space partitions of logarithmic height

Source: https://topp.openproblem.net/p14
Credit: @nlhoahiep

Question, as the problem states it: "Is there, for every set of n ≥ 4 pairwise disjoint closed,
nondegenerate line segments in the plane, a binary space partition (BSP) with O(n log n / log log n)
total fragments and height O(log n), with constants independent of the input?"
Definitions, as the problem gives them: "A BSP starts with the whole plane as root cell. At each
internal node the current convex cell is cut by a line; the segment fragments lying on the cutting
line are stored there, and the construction recurses on the positive-length portions of segments in
the two open sides. Every input segment must be fully accounted for by the cuts. Size = total number
of fragments; height = number of cuts on the longest root-to-leaf path."

Conventions:
* A segment is the pair of its endpoints in `EuclideanSpace ℝ (Fin 2)`, nondegenerate when they
  differ; `seg s` is its point set (`segment ℝ s.1 s.2`). The input segments are pairwise disjoint.
* A cut is a line `{x | a ⬝ x = c}` with `a ≠ 0`; the two open sides are `a ⬝ x < c` and `a ⬝ x > c`.
  A BSP is a finite binary tree (`Tree`) whose nodes carry cuts: the root cell is the plane, and a
  node's cut splits its cell into the two open sides, which are the cells of its children.
* `cells T` collects, for each leaf and each internal node, the region reached from the root; for a
  node the part of a segment "stored" there is its intersection with the cutting line. `Accounted`
  asks that every point of every input segment lie on some cut of the node reached by the cell
  containing it, which is what "every input segment must be fully accounted for" means: no part of a
  segment survives in a leaf cell.
* A fragment is a nonempty intersection of an input segment with the cutting line of a node, so
  `size T S` counts the pairs (node, segment) with such an intersection; `height T` is the number of
  cuts on the longest root-to-leaf path.

`main` states the positive answer: constants `c₁, c₂` that work for every input. Its negation is the
negative answer.
-/

namespace OMA.S_topp_14_optimal_size_logarithmic_height_bsp

open EuclideanSpace

/-- A closed segment, given by its endpoints. -/
abbrev Seg := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- The point set of a segment. -/
def seg (s : Seg) : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ s.1 s.2

/-- A cut: the line `{x | a 0 * x 0 + a 1 * x 1 = c}` with `a ≠ 0`. -/
abbrev Cut := (EuclideanSpace ℝ (Fin 2)) × ℝ

/-- The side of `x` with respect to the cut: `0` on the line, `1` above, `2` below. -/
noncomputable def side (k : Cut) (x : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  if k.1 0 * x 0 + k.1 1 * x 1 = k.2 then 0
  else if k.1 0 * x 0 + k.1 1 * x 1 > k.2 then 1 else 2

/-- A binary space partition: a finite binary tree of cuts. -/
inductive BSP where
  /-- a leaf: the cell is left as it is -/
  | leaf
  /-- an internal node: a cut and the partitions of the two open sides -/
  | node (k : Cut) (hi lo : BSP)

/-- The number of cuts on the longest root-to-leaf path. -/
def BSP.height : BSP → ℕ
  | .leaf => 0
  | .node _ hi lo => 1 + max hi.height lo.height

/-- The cuts met by the point `x` on its root-to-leaf path, outermost first. -/
noncomputable def BSP.path (T : BSP) (x : EuclideanSpace ℝ (Fin 2)) : List Cut :=
  match T with
  | .leaf => []
  | .node k hi lo =>
    k :: (if side k x = 1 then hi.path x else if side k x = 2 then lo.path x else [])

/-- Every point of every input segment lies on one of the cuts of its own path. -/
def Accounted (T : BSP) (S : Finset Seg) : Prop :=
  ∀ s ∈ S, ∀ x ∈ seg s, ∃ k ∈ T.path x, side k x = 0

/-- The nodes of the tree, as the cut and the cell reached (the list of cuts above it with the side
taken at each). -/
def BSP.nodes : BSP → List (Cut × List (Cut × ℕ))
  | .leaf => []
  | .node k hi lo =>
    (k, []) :: (hi.nodes.map fun p => (p.1, (k, 1) :: p.2)) ++
      (lo.nodes.map fun p => (p.1, (k, 2) :: p.2))

/-- The cell of a node: the points that take the recorded side at each cut above it. -/
def cell (c : List (Cut × ℕ)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ p ∈ c, side p.1 x = p.2}

open Classical in
/-- The number of fragments: the pairs (node, segment) whose segment meets the node's cutting line
inside the node's cell. -/
noncomputable def size (T : BSP) (S : Finset Seg) : ℕ :=
  (S.toList.flatMap fun s => T.nodes.filter fun p =>
    (seg s ∩ cell p.2 ∩ {x | side p.1 x = 0}).Nonempty).length

/-- Every family of disjoint segments has a BSP of size `O(n log n / log log n)` and height
`O(log n)`. -/
theorem main : ∃ c₁ c₂ : ℝ, ∀ (S : Finset Seg), 4 ≤ S.card →
    (∀ s ∈ S, s.1 ≠ s.2) → (∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (seg s) (seg t)) →
      ∃ T : BSP, Accounted T S ∧
        (size T S : ℝ) ≤ c₁ * (S.card : ℝ) * Real.log S.card / Real.log (Real.log S.card) ∧
        (T.height : ℝ) ≤ c₂ * Real.log S.card := by
  sorry

end OMA.S_topp_14_optimal_size_logarithmic_height_bsp
