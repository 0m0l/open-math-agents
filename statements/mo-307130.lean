import Mathlib

/-!
# A lattice tiling with pairwise incommensurate triangles

Source: https://mathoverflow.net/questions/307130 (Joseph O'Rourke).
Formalization: by14.

An effective scheme supplies the integer coordinates of all three corners of tile n.
The closed triangles cover the Euclidean plane and have pairwise disjoint interiors.
Vertices of one tile may lie in the interior of another tile's edge, as in the source
diagram. Across distinct tiles the areas differ, the side-length sets are disjoint, and
the sets of interior angles are disjoint. The absolute integer determinant below is
twice the Euclidean area. The question asks for the planar construction.
-/

namespace OMA.S_mo_307130

abbrev Tile := Fin 3 → ℤ × ℤ

noncomputable def vertex (T : Tile) (i : Fin 3) : ℂ :=
  ⟨((T i).1 : ℝ), ((T i).2 : ℝ)⟩

noncomputable def region (T : Tile) : Set ℂ := convexHull ℝ (Set.range (vertex T))

def twiceArea (T : Tile) : ℤ :=
  |((T 1).1 - (T 0).1) * ((T 2).2 - (T 0).2) -
   ((T 1).2 - (T 0).2) * ((T 2).1 - (T 0).1)|

noncomputable def side (T : Tile) (i : Fin 3) : ℝ :=
  dist (vertex T i) (vertex T (i + 1))

noncomputable def angleAt (T : Tile) (i : Fin 3) : ℝ :=
  InnerProductGeometry.angle (vertex T (i + 1) - vertex T i)
    (vertex T (i + 2) - vertex T i)

theorem main :
    ∃ tile : ℕ → Tile,
      (∀ i : Fin 3, Computable (fun n => tile n i)) ∧
      (∀ n, 0 < twiceArea (tile n)) ∧
      (∀ z : ℂ, ∃ n, z ∈ region (tile n)) ∧
      ∀ m n : ℕ, m ≠ n →
        Disjoint (interior (region (tile m))) (interior (region (tile n))) ∧
        twiceArea (tile m) ≠ twiceArea (tile n) ∧
        ∀ i j : Fin 3, side (tile m) i ≠ side (tile n) j ∧
          angleAt (tile m) i ≠ angleAt (tile n) j := by
  sorry

end OMA.S_mo_307130
