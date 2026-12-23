import Mathlib

/-!
# Is the Hausdorff dimension of the Apollonian gasket irrational?

Source: https://mathoverflow.net/questions/509304
Credit: @ymontenegro

The question: "The Hausdorff dimension of the Apollonian gasket has been computed to 128 digits (by
Vytnova and Wormell). The first few digits are 1.3056867… Is it known whether this number is
irrational?" `main` states the underlying claim: this dimension is irrational.

Formalization notes:
- We use the standard gasket bounded by the unit circle, whose root Descartes quadruple has
  curvatures `(-1, 2, 2, 3)`. Full Apollonian packings are Möbius-equivalent on the Riemann sphere,
  and Möbius maps preserve Hausdorff dimension. The residual sets therefore all have the same
  dimension, which is also the dimension of the triangular gasket model used by Vytnova–Wormell.
- A circle is encoded as `(k, w)`, where `k` is its signed curvature (negative for the outer circle)
  and `w = k · center`. The packing is the orbit of the root quadruple under the four Apollonian
  reflections `S_i`. Each `S_i` replaces the `i`-th circle by the other circle tangent to the
  remaining three: `k_i' = 2 (k_j + k_l + k_m) - k_i`, and the same rule for `w`, by the complex
  Descartes theorem (Lagarias–Mallows–Wilks). Every circle in the orbit has `k ≠ 0`.
- The gasket is the closure of the union of all circles of the packing. Equivalently, it is the closed
  unit disk minus the open disks bounded by the inner circles.
- `dimH` takes values in `ℝ≥0∞`. Here it is at most `2`, so `toReal` loses nothing.
-/

namespace OMA.S_mo_509304

/-- The root Descartes quadruple `(k, k · center)`: the unit circle (curvature `-1`), the circles of
radius `1/2` centred at `±1/2`, and the circle of radius `1/3` centred at `2i/3`. -/
noncomputable def q₀ : Fin 4 → ℝ × ℂ :=
  ![(-1, 0), (2, 1), (2, -1), (3, 2 * Complex.I)]

/-- The Apollonian reflection `S_i`: replace the `i`-th circle `c_i` by `2 (Σ_{j ≠ i} c_j) - c_i`. -/
noncomputable def reflect (q : Fin 4 → ℝ × ℂ) (i : Fin 4) : Fin 4 → ℝ × ℂ :=
  Function.update q i (2 • ((∑ j, q j) - q i) - q i)

/-- The Descartes quadruple obtained from the root one by applying the reflections listed in `l`. -/
noncomputable def quad (l : List (Fin 4)) : Fin 4 → ℝ × ℂ :=
  l.foldl reflect q₀

/-- The circle with signed curvature `c.1` and `c.2 = c.1 · center`. -/
noncomputable def circ (c : ℝ × ℂ) : Set ℂ :=
  {z | ‖z - c.2 / (c.1 : ℂ)‖ = 1 / |c.1|}

/-- The Apollonian gasket: the closure of the union of all circles of the packing. -/
noncomputable def gasket : Set ℂ :=
  closure (⋃ l : List (Fin 4), ⋃ i : Fin 4, circ (quad l i))

theorem main : Irrational (dimH gasket).toReal := by
  sorry

end OMA.S_mo_509304
