import Mathlib

/-!
# Face-to-face tilings of ℝ³ by combinatorial dodecahedra

Source [MathOverflow 475104](https://mathoverflow.net/questions/475104).
-/

namespace OMA.S_mo_475104

open Set

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A regular dodecahedron from the eight cube vertices and the twelve remaining vertices
given by the golden ratio. -/
noncomputable def regularDodecahedron : Set Space :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let signs : Set ℝ := {-1, 1}
  convexHull ℝ {x : Space | (∀ i, x i ∈ signs) ∨ ∃ u ∈ signs, ∃ v ∈ signs,
    (x 0 = 0 ∧ x 1 = u / φ ∧ x 2 = v * φ) ∨
    (x 0 = u / φ ∧ x 1 = v * φ ∧ x 2 = 0) ∨
    (x 0 = v * φ ∧ x 1 = 0 ∧ x 2 = u / φ)}

/-- The face lattice of a polytope, ordered by inclusion. All its faces are exposed. -/
abbrev Faces (P : Set Space) := {F : Set Space // IsExposed ℝ P F}

/-- A full-dimensional convex polytope with the face lattice of a regular dodecahedron.
Its facets are the actual two-dimensional faces, so their common edges have dihedral angles
strictly below $\pi$. -/
def IsDodecahedral (P : Set Space) : Prop :=
  (interior P).Nonempty ∧ (∃ V : Finset Space, P = convexHull ℝ (V : Set Space)) ∧
    Nonempty (Faces P ≃o Faces regularDodecahedron)

/-- Tiles cover space and intersect along faces of both tiles. A point in the relative
interiors of faces of dimension $d$ belongs to exactly $4-d$ tiles. The positive count
also rules out infinitely many tiles through a point. -/
def IsFaceToFaceTiling (tiles : Set (Set Space)) : Prop :=
  (⋃ P ∈ tiles, P) = univ ∧
    (∀ P ∈ tiles, ∀ Q ∈ tiles, P ≠ Q →
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q)) ∧
    ∀ x : Space, ∃ d : ℕ, d ≤ 3 ∧
      {P ∈ tiles | x ∈ P}.ncard = 4 - d ∧
      ∀ P ∈ tiles, x ∈ P → ∃ F : Set Space,
        IsExposed ℝ P F ∧ x ∈ intrinsicInterior ℝ F ∧
          Module.finrank ℝ (affineSpan ℝ F).direction = d

/-- The conjectured negative answer to the tiling question. The tiles may vary in shape
while sharing the dodecahedral incidence structure. -/
theorem main :
    ¬ ∃ tiles : Set (Set Space),
      (∀ P ∈ tiles, IsDodecahedral P) ∧ IsFaceToFaceTiling tiles := by
  sorry

end OMA.S_mo_475104
