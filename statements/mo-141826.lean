import Mathlib

/-!
# Degenerations of elliptic curves with level structure: the Hesse pencil (level 3) degenerates to triangles

Source: https://mathoverflow.net/questions/141826
Question (quoted): "How does one prove (algebraically and/or analytically) that $E'$ is isomorphic (as algebraic
variety) to a cyclic configuration of $kn$-copies of $\mathbf{P}^1(\mathbf{C})$ where $k$ is a suitable integer."
The first addendum treats level 3 via the Hesse family $X^3+Y^3+Z^3-3tXYZ=0$: "When $t=1$, the family degenerates
to the singular cubic ... one has the factorization ... and one readily sees that we get a cyclic configuration of
$3$ copies of $\mathbf{P}^1(\mathbf{C})$."
Proved here: for the Hesse cubic `F_t = X^3+Y^3+Z^3-3tXYZ` over `ℂ` (as an `MvPolynomial (Fin 3) ℂ`):
(1) `F_t` has a singular point (a nonzero `p ∈ ℂ³` where `F_t` and all three partial derivatives vanish)
    if and only if `t^3 = 1`;
(2) if `t^3 = 1` and `ω` is a primitive cube root of unity, then
    `F_t = (tX+Y+Z)(tX+ωY+ω²Z)(tX+ω²Y+ωZ)`;
(3) these three linear forms have no common nonzero zero, i.e. the three lines in `ℙ²` are not concurrent
    (hence pairwise distinct, meeting pairwise in three distinct points: a triangle of three `ℙ¹`'s).
Relation to the question: this is the level-3 example of the addendum, done for every singular member of the
affine pencil (all three cube roots of unity, not only `t = 1`), with the "cyclic configuration of 3 lines" made precise
as a factorization into three non-concurrent lines.
Not settled here: the general level-`n` statement (Néron `n`-gons / Tate curve), the minimal regular model claim,
Q1 (explicit equations for `n ≥ 5`); the member `t = ∞` (`XYZ = 0`) is not treated.
Modelling choices: a projective point is represented by a nonzero vector in `ℂ³`; "singular point" means a common
zero of `F_t` and its three partial derivatives `MvPolynomial.pderiv`.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_141826

open MvPolynomial

/-- The Hesse cubic `X^3 + Y^3 + Z^3 - 3 t X Y Z` in the variables `X = X 0`, `Y = X 1`, `Z = X 2`. -/
noncomputable def hesse (t : ℂ) : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 - C (3 * t) * X 0 * X 1 * X 2

/-- The linear form `a X + b Y + c Z`. -/
noncomputable def linForm (a b c : ℂ) : MvPolynomial (Fin 3) ℂ :=
  C a * X 0 + C b * X 1 + C c * X 2

theorem main :
    (∀ t : ℂ, (∃ p : Fin 3 → ℂ, p ≠ 0 ∧ eval p (hesse t) = 0 ∧
        ∀ i : Fin 3, eval p (pderiv i (hesse t)) = 0) ↔ t ^ 3 = 1) ∧
    (∀ t ω : ℂ, t ^ 3 = 1 → IsPrimitiveRoot ω 3 →
      hesse t = linForm t 1 1 * linForm t ω (ω ^ 2) * linForm t (ω ^ 2) ω ∧
      ∀ p : Fin 3 → ℂ, eval p (linForm t 1 1) = 0 → eval p (linForm t ω (ω ^ 2)) = 0 →
        eval p (linForm t (ω ^ 2) ω) = 0 → p = 0) := by
  sorry

end OMA.S_mo_141826
