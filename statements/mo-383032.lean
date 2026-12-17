import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Which `n`-gons of diameter 1 maximize the moment of inertia?

Source: https://mathoverflow.net/questions/383032, question body: among convex plane `n`-gons of
diameter `1`, which maximize the moment of inertia about the axis through the center of mass
normal to the plane?
Credit: @yhay81

This file states the answer for `n = 3`: the equilateral triangle of side `1` is optimal.
Conventions: the triangle has vertices `(x₁, y₁), (x₂, y₂), (x₃, y₃)` in the Euclidean plane;
diameter at most `1` means the three squared side lengths are at most `1`. The triangle is a
uniform lamina of density `1`, whose polar moment of inertia about its centroid is the
classical closed form `I = A (a² + b² + c²) / 36`, with `A` the area (half the absolute value of
the cross product of two edge vectors) and `a, b, c` the side lengths; the statement uses this
closed form as the definition. Degenerate triangles are allowed (they have `I = 0`). Stated:
`I ≤ √3/48` for every such triangle, with equality for the equilateral triangle of side `1`.

Not stated here: the question for `n ≥ 4`, which is open (the thread has no answer).
-/

namespace OMA.S_mo_383032

/-- The polar moment of inertia about the centroid of the uniform triangle with the given
vertices, `A (a² + b² + c²) / 36`. -/
noncomputable def inertia (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) : ℝ :=
  |(x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁)| / 2 *
    (((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) + ((x₃ - x₂) ^ 2 + (y₃ - y₂) ^ 2) +
      ((x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2)) / 36

/-- Among triangles of diameter at most `1`, the equilateral triangle of side `1` maximizes the
polar moment of inertia about the centroid; the maximum is `√3/48`. -/
theorem main :
    (∀ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ, (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 ≤ 1 →
        (x₃ - x₂) ^ 2 + (y₃ - y₂) ^ 2 ≤ 1 → (x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2 ≤ 1 →
          inertia x₁ y₁ x₂ y₂ x₃ y₃ ≤ √3 / 48) ∧
      inertia 0 0 1 0 (1 / 2) (√3 / 2) = √3 / 48 := by
  sorry

end OMA.S_mo_383032
