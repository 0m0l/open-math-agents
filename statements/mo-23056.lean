import Mathlib

/-!
# Maximizing the convex-hull area of a planar tree linkage

Source: https://mathoverflow.net/questions/23056/when-is-the-area-of-the-convex-hull-of-a-tree-like-linkage-maximal

Number the vertices starting at a root and give each remaining vertex a parent
of smaller index. Every finite rooted tree admits such a numbering. A layout
places the root at the origin and realizes each prescribed edge length.
Edges are allowed to intersect. Fixing the root does not affect area.

For each positive integer `m`, assign every edge a direction from the grid
`-π + 2πk/m` for `0 ≤ k ≤ m`. The two endpoint directions coincide and the
value of the direction at the root is unused. If `R = nL` where `n` is the
number of edges and `L` bounds their lengths, set `d = 2πR/m`.
A best grid layout is within `8Rd + 4d²` of the global maximum in area.
A feasible layout is exactly maximizing if its area dominates every grid
layout at every positive resolution.
-/

namespace OMA.S_mo_23056

open Set MeasureTheory

abbrev Plane := ℝ × ℝ

def vertexHull {ι : Type*} (p : ι → Plane) : Set Plane := convexHull ℝ (Set.range p)

noncomputable def hullArea {ι : Type*} (p : ι → Plane) : ℝ := (volume (vertexHull p)).toReal

def squaredLength (u : Plane) : ℝ := u.1^2 + u.2^2

noncomputable def direction (l θ : ℝ) : Plane := (l * Real.cos θ, l * Real.sin θ)

noncomputable def angleStep (m : ℕ) : ℝ := 2 * Real.pi / m

noncomputable def gridAngle (m : ℕ) (k : Fin (m+1)) : ℝ := -Real.pi + k.val * angleStep m

/-- Rooted tree with vertices numbered so each nonroot parent precedes its child. -/
structure RootedTree (n : ℕ) where
  parent : Fin (n+1) → Fin (n+1)
  parent_lt : ∀ {i}, i ≠ 0 → (parent i).val < i.val

def IsLayout {n : ℕ} (tree : RootedTree n) (length : Fin (n+1) → ℝ)
    (p : Fin (n+1) → Plane) : Prop :=
  p 0 = 0 ∧ ∀ i, i ≠ 0 → squaredLength (p i - p (tree.parent i)) = (length i)^2

noncomputable def place {n : ℕ} (tree : RootedTree n) (edge : Fin (n+1) → Plane)
    (i : Fin (n+1)) : Plane :=
  if _h : i = 0 then 0 else place tree edge (tree.parent i) + edge i
termination_by i.val
decreasing_by exact tree.parent_lt _h

noncomputable def gridLayout {n : ℕ} (tree : RootedTree n) (length : Fin (n+1) → ℝ)
    (m : ℕ) (k : Fin (n+1) → Fin (m+1)) : Fin (n+1) → Plane :=
  place tree (fun i => direction (length i) (gridAngle m (k i)))

/-- Attainment, certified finite-grid approximation, and an exact characterization. -/
theorem main : ∀ (n : ℕ) (tree : RootedTree n) (length : Fin (n+1) → ℝ) (L : ℝ),
    0 ≤ L → (∀ i, 0 ≤ length i ∧ length i ≤ L) →
    (∃ p : Fin (n+1) → Plane, IsLayout tree length p ∧
      ∀ q : Fin (n+1) → Plane, IsLayout tree length q → hullArea q ≤ hullArea p) ∧
    (∀ m : ℕ, 0 < m →
      let R := (n : ℝ) * L
      let d := R * angleStep m
      ∃ k : Fin (n+1) → Fin (m+1),
        IsLayout tree length (gridLayout tree length m k) ∧
        ∀ p : Fin (n+1) → Plane, IsLayout tree length p →
          hullArea p ≤ hullArea (gridLayout tree length m k) + (8 * R * d + 4 * d^2)) ∧
    ∀ p : Fin (n+1) → Plane, IsLayout tree length p →
      ((∀ q : Fin (n+1) → Plane, IsLayout tree length q → hullArea q ≤ hullArea p) ↔
       (∀ m : ℕ, 0 < m → ∀ k : Fin (n+1) → Fin (m+1),
         hullArea (gridLayout tree length m k) ≤ hullArea p)) := by
  sorry

end OMA.S_mo_23056
