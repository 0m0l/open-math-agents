import Mathlib.Analysis.Real.Sqrt

/-!
# MathOverflow 435255: Discrete Isoperimetric Problem for Tetrahedra

Source: https://mathoverflow.net/questions/435255

Among all closed piecewise linear surfaces in `ℝ³` with the combinatorial connectivity of a
tetrahedron (the simplest of the five Platonic solids, given by four vertices
`p : Fin 4 → (Fin 3 → ℝ)`), the regular tetrahedron uniquely optimizes the 3D isoperimetric
ratio `V² / A³`, and every optimizer is invariant under the full tetrahedral symmetry group
`S₄ ≅ T_d`:

1. **Sharp tetrahedral isoperimetric inequality**: For every four vertices `p : Fin 4 → (Fin 3 → ℝ)`,
   `216 * √3 * (tetraVol p)² ≤ (tetraArea p)³`.
2. **Rigidity and `T_d` symmetry**: For any non-degenerate tetrahedron (`0 < tetraVol p`),
   equality holds if and only if every vertex permutation `σ : Equiv.Perm (Fin 4)` preserves all
   pairwise Euclidean distances between vertices (i.e. acts by a Euclidean isometry).
3. **Existence**: There exists a non-degenerate tetrahedron achieving equality.
-/

namespace OMA.S_mo_435255

/-- Vector difference in `ℝ³`. -/
def vecSub (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => x i - y i

/-- Standard Euclidean dot product in `ℝ³`. -/
def dot3 (x y : Fin 3 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Standard cross product in `ℝ³`. -/
def cross3 (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i =>
    match i with
    | 0 => x 1 * y 2 - x 2 * y 1
    | 1 => x 2 * y 0 - x 0 * y 2
    | 2 => x 0 * y 1 - x 1 * y 0

/-- Euclidean norm in `ℝ³`. -/
noncomputable def norm3 (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (dot3 x x)

/-- Area of the Euclidean triangle with vertices `a`, `b`, `c` in `ℝ³`. -/
noncomputable def triArea (a b c : Fin 3 → ℝ) : ℝ :=
  norm3 (cross3 (vecSub b a) (vecSub c a)) / 2

/-- Total surface area of the closed piecewise linear tetrahedral surface with vertices `p`. -/
noncomputable def tetraArea (p : Fin 4 → (Fin 3 → ℝ)) : ℝ :=
  triArea (p 1) (p 2) (p 3) +
  triArea (p 0) (p 2) (p 3) +
  triArea (p 0) (p 3) (p 1) +
  triArea (p 0) (p 1) (p 2)

/-- Volume of the tetrahedron with vertices `p`. -/
noncomputable def tetraVol (p : Fin 4 → (Fin 3 → ℝ)) : ℝ :=
  |dot3 (vecSub (p 1) (p 0)) (cross3 (vecSub (p 2) (p 0)) (vecSub (p 3) (p 0)))| / 6

/-- Sharp 3D discrete isoperimetric inequality for tetrahedral piecewise linear surfaces,
together with full `S₄` symmetry rigidity and existence of an optimizer. -/
theorem main :
    (∀ p : Fin 4 → (Fin 3 → ℝ),
      216 * Real.sqrt 3 * (tetraVol p) ^ 2 ≤ (tetraArea p) ^ 3) ∧
    (∀ p : Fin 4 → (Fin 3 → ℝ),
      0 < tetraVol p →
      ((tetraArea p) ^ 3 = 216 * Real.sqrt 3 * (tetraVol p) ^ 2 ↔
        ∀ σ : Equiv.Perm (Fin 4), ∀ i j : Fin 4,
          norm3 (vecSub (p (σ i)) (p (σ j))) = norm3 (vecSub (p i) (p j)))) ∧
    (∃ p : Fin 4 → (Fin 3 → ℝ),
      0 < tetraVol p ∧
      (tetraArea p) ^ 3 = 216 * Real.sqrt 3 * (tetraVol p) ^ 2) := by
  sorry

end OMA.S_mo_435255
