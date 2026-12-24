import Mathlib

/-!
# Three small Salem numbers: is there an integral interlacer after a cyclotomic supplement?

Source: https://doi.org/10.5281/zenodo.25514173
Credit: @SkylerIreland

For an integer `j ≥ 1` let `Ψ_j ∈ ℤ[Y]` be the minimal polynomial of `2 cos(2π/j)` (so
`Ψ_1 = Y - 2`, `Ψ_2 = Y + 2`, `Ψ_3 = Y + 1`). For a monic polynomial `p ∈ ℤ[Y]` whose roots are
real and simple, call a monic polynomial `h ∈ ℤ[Y]` of degree `deg p - 1` a strict interlacer of
`p` if `h(y) p'(y) > 0` at every root `y` of `p`.

Let `M_1 = z⁴⁴ - z⁴³ - z³⁷ - z³³ + z²⁵ + z²² + z¹⁹ - z¹¹ - z⁷ - z + 1`,
`M_2 = z⁴⁰ - z³⁷ - z³⁵ - z³³ - z³¹ - z²⁹ + z²⁶ + z²⁴ + z²² + z²⁰ + z¹⁸ + z¹⁶ + z¹⁴ - z¹¹ - z⁹ - z⁷ - z⁵ - z³ + 1`
and `M_3 = z⁴⁶ - z⁴² - z⁴¹ - z⁴⁰ - z³⁹ + z²⁵ + z²⁴ + z²³ + z²² + z²¹ - z⁷ - z⁶ - z⁵ - z⁴ + 1` be the
minimal polynomials of the Salem numbers `1.2851991792…`, `1.2924186575…` and `1.2929007217…`, and
let `R_i ∈ ℤ[Y]` be the trace polynomial of `M_i`: `M_i(z) = z^{n_i} R_i(z + 1/z)` with
`n_i = 22, 20, 23`. Question: is there an index `i ∈ {1, 2, 3}` and a finite set `J` of positive
integers such that `R_i ∏_{j ∈ J} Ψ_j` has a strict interlacer?

The index `i` runs over `Fin 3`. `R_i` is given by the identity `M_i(z) = z^{n_i} R_i(z + 1/z)` for
every nonzero complex `z`, which determines it. The roots of `R_i ∏ Ψ_j` are real and simple, and
the interlacing condition is required at each real root.
-/

namespace OMA.S_three_small_salem_numbers_is_there_an_integral_interlacer_af_p_0126

open Polynomial

/-- `Ψ_j`, the minimal polynomial of `2 cos(2π/j)` over `ℤ`. -/
noncomputable def Psi (j : ℕ) : ℤ[X] :=
  minpoly ℤ (2 * Real.cos (2 * Real.pi / j))

/-- `M_1`. -/
noncomputable def M1 : ℤ[X] :=
  X ^ 44 - X ^ 43 - X ^ 37 - X ^ 33 + X ^ 25 + X ^ 22 + X ^ 19 - X ^ 11 - X ^ 7 - X + 1

/-- `M_2`. -/
noncomputable def M2 : ℤ[X] :=
  X ^ 40 - X ^ 37 - X ^ 35 - X ^ 33 - X ^ 31 - X ^ 29 + X ^ 26 + X ^ 24 + X ^ 22 + X ^ 20 +
    X ^ 18 + X ^ 16 + X ^ 14 - X ^ 11 - X ^ 9 - X ^ 7 - X ^ 5 - X ^ 3 + 1

/-- `M_3`. -/
noncomputable def M3 : ℤ[X] :=
  X ^ 46 - X ^ 42 - X ^ 41 - X ^ 40 - X ^ 39 + X ^ 25 + X ^ 24 + X ^ 23 + X ^ 22 + X ^ 21 -
    X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 + 1

/-- `R` is the trace polynomial of `M`: `M(z) = z^n R(z + 1/z)` for every nonzero `z`. -/
def IsTrace (M R : ℤ[X]) (n : ℕ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → aeval z M = z ^ n * aeval (z + z⁻¹) R

/-- `h` is a strict interlacer of `p`. -/
def IsStrictInterlacer (p h : ℤ[X]) : Prop :=
  h.Monic ∧ h.natDegree + 1 = p.natDegree ∧
    ∀ y : ℝ, aeval y p = 0 → 0 < aeval y h * aeval y (derivative p)

theorem main : ∃ i : Fin 3, ∃ R : ℤ[X], IsTrace (![M1, M2, M3] i) R (![22, 20, 23] i) ∧
    ∃ J : Finset ℕ, (∀ j ∈ J, 1 ≤ j) ∧
      ∃ h : ℤ[X], IsStrictInterlacer (R * ∏ j ∈ J, Psi j) h := by
  sorry

end OMA.S_three_small_salem_numbers_is_there_an_integral_interlacer_af_p_0126
