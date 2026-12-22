import Mathlib

/-!
# The four singular points of the surface `z^3 = y(y^2 - x^2)(x - 1)`

Source: https://mathoverflow.net/questions/80329, question body (first paragraph).
Credit: @yhay81

The asker studies the surface `X = Z(z^3 - y(y^2 - x^2)(x - 1))` in `𝔸^3` over an algebraically
closed field of characteristic different from `3`, and states that it has four singularities
(the question itself then asks about `Pic(T)`, `Cl(T_𝔪)` and the completion at the origin).

A point of `X` is singular when `F = z^3 - y(y^2 - x^2)(x - 1)` and its three partial
derivatives vanish there. Expanded by hand,
`∂F/∂x = -y(y^2 - 3x^2 + 2x)`, `∂F/∂y = -(3y^2 - x^2)(x - 1)`, `∂F/∂z = 3z^2`.
This statement says that, over any field `K` in which `2 ≠ 0` and `3 ≠ 0`, the singular points
with coordinates in `K` are exactly `(0,0,0)`, `(1,0,0)`, `(1,1,0)` and `(1,-1,0)`, and that
these are four distinct points. Algebraic closedness is not needed. The hypothesis `2 ≠ 0` is
added to the source's `3 ≠ 0`: in characteristic `2` the lines `y = x` and `y = -x` coincide,
`F = z^3 - y(y - x)^2(x - 1)`, and every point of the line `y = x, z = 0` is singular, so the
count of four needs it.

Not stated here: the claims about the class group, the nature of the singularity at the origin
and the questions about `Pic(T)`, `Cl(T_𝔪)` and the completion.
-/

namespace OMA.S_mo_80329

/-- The defining polynomial of the surface, as a function on `K^3`. -/
def F {K : Type*} [Field K] (p : K × K × K) : K :=
  p.2.2 ^ 3 - p.2.1 * (p.2.1 ^ 2 - p.1 ^ 2) * (p.1 - 1)

/-- `∂F/∂x`. -/
def Fx {K : Type*} [Field K] (p : K × K × K) : K :=
  -(p.2.1 * (p.2.1 ^ 2 - 3 * p.1 ^ 2 + 2 * p.1))

/-- `∂F/∂y`. -/
def Fy {K : Type*} [Field K] (p : K × K × K) : K :=
  -((3 * p.2.1 ^ 2 - p.1 ^ 2) * (p.1 - 1))

/-- `∂F/∂z`. -/
def Fz {K : Type*} [Field K] (p : K × K × K) : K := 3 * p.2.2 ^ 2

/-- Over a field with `2 ≠ 0` and `3 ≠ 0`, the surface `z^3 = y(y^2 - x^2)(x - 1)` has exactly
the four singular points `(0,0,0)`, `(1,0,0)`, `(1,1,0)`, `(1,-1,0)`. -/
theorem main : ∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
    {p : K × K × K | F p = 0 ∧ Fx p = 0 ∧ Fy p = 0 ∧ Fz p = 0} =
        {(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, -1, 0)} ∧
      ({(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, -1, 0)} : Set (K × K × K)).ncard = 4 := by
  sorry

end OMA.S_mo_80329
