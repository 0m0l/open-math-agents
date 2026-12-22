import Mathlib.Analysis.Complex.Basic

/-!
# Clemens' map from `{ab' = a'b}` onto the quadric cone `w² + x² + y² + z² = 0`

Source: https://mathoverflow.net/questions/181272, question body (the question has no
answer). Describing a neighbourhood of a `(-1,-1)`-curve, the asker (citing C. H. Clemens,
"Double Solids") uses the map `L ⊕ L → {w² + x² + y² + z² = 0} ⊂ ℂ⁴`,
`w = a + b'`, `x = i(a - b')`, `y = a' - b`, `z = i(a' + b)`, where `a, b` and `a', b'` are
the coordinates on the two copies of `L` and satisfy `ab' - a'b = 0`.
Credit: @yhay81

Conventions. A point `(a, b, a', b')` of `ℂ⁴` is a pair of pairs `((a, b), (a', b'))`, and a
point `(w, x, y, z)` of `ℂ⁴` is `((w, x), (y, z))`; `i` is `Complex.I`. The relation
`ab' - a'b = 0` cuts out the image of `L ⊕ L` in `ℂ⁴` (the two vectors lie on a common line).

Stated here: the map sends the hypersurface `{ab' - a'b = 0}` into the quadric cone
`{w² + x² + y² + z² = 0}`, and it is a bijection between the two (`Set.BijOn`).

Not stated: the geometry of `L ⊕ L → ℂ⁴` (that it contracts the zero section), the symplectic
forms, and the question's ask (a closed 2-form degenerate only along the sphere).
-/

namespace OMA.S_mo_181272

/-- Clemens' map `(a, b, a', b') ↦ (a + b', i(a - b'), a' - b, i(a' + b))`. -/
noncomputable def clemens (p : (ℂ × ℂ) × (ℂ × ℂ)) : (ℂ × ℂ) × (ℂ × ℂ) :=
  ((p.1.1 + p.2.2, Complex.I * (p.1.1 - p.2.2)), (p.2.1 - p.1.2, Complex.I * (p.2.1 + p.1.2)))

/-- The map is a bijection from `{ab' - a'b = 0}` onto the quadric cone
`{w² + x² + y² + z² = 0}`. -/
theorem main : Set.BijOn clemens {p | p.1.1 * p.2.2 - p.2.1 * p.1.2 = 0}
    {q | q.1.1 ^ 2 + q.1.2 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 0} := by
  sorry

end OMA.S_mo_181272
