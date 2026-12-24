import Mathlib

/-!
# Explicit non-rational 5-torsion point on X₀(11) over ℚ(ζ₅)

Source: https://mathoverflow.net/questions/489805 (comment on the question, score 2).

Formalizes the explicit remark giving a 5-torsion point on the Weierstrass model
`E : y² + y = x³ - x² - 10x - 20` of `X₀(11)` defined over `ℚ(ζ₅)` (with `ζ = exp(2πi/5)`)
but not over `ℚ`:

  `x = -(8 + 11 (ζ² + ζ³)) / 5`,   `y = -(8 + 11 (ζ + 2 ζ² - ζ³)) / 5`.

Specifically, we state that:
1. `E` is an elliptic curve over `ℂ` (`E.IsElliptic`).
2. There is a nonsingular affine point `P = (x, y)` on `E` with `addOrderOf P = 5` (equivalently
   `P ≠ 0` and `5 • P = 0`).
3. `x` and `y` lie in `Algebra.adjoin ℚ {ζ}`, while `x ∉ Set.range (algebraMap ℚ ℂ)`.
4. Every nonzero multiple `k • P` (`k = 1, 2, 3, 4`) has `x`-coordinate in
   `Algebra.adjoin ℚ {(Real.sqrt 5 : ℂ)}` (in fact outside `ℚ`) and satisfies `(y' + 1/2).re = 0`
   (i.e. `y' + 1/2` is purely imaginary).

Notes on conventions:
- The elliptic curve is modeled via Mathlib's `WeierstrassCurve ℂ` with
  `⟨0, -1, 1, -10, -20⟩` and its affine point group `E.toAffine.Point`.
- This formalizes the concrete comment remark on `mo-489805`; it does not formalize the full
  scheme-theoretic splitting `E[5] ≃ ℤ/5ℤ × μ₅` or Emerton's descent exposition.

Credit: @yhay81
-/

namespace OMA.S_mo_489805

theorem main :
    let E : WeierstrassCurve ℂ := ⟨0, -1, 1, -10, -20⟩
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    let x : ℂ := -(8 + 11 * (ζ ^ 2 + ζ ^ 3)) / 5
    let y : ℂ := -(8 + 11 * (ζ + 2 * ζ ^ 2 - ζ ^ 3)) / 5
    E.IsElliptic ∧
      ∃ hns : E.toAffine.Nonsingular x y,
        let P : E.toAffine.Point := WeierstrassCurve.Affine.Point.some x y hns
        addOrderOf P = 5 ∧
          x ∈ Algebra.adjoin ℚ ({ζ} : Set ℂ) ∧
          y ∈ Algebra.adjoin ℚ ({ζ} : Set ℂ) ∧
          x ∉ Set.range (algebraMap ℚ ℂ) ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
            ∃ (x' y' : ℂ) (h' : E.toAffine.Nonsingular x' y'),
              k • P = WeierstrassCurve.Affine.Point.some x' y' h' ∧
              x' ∈ Algebra.adjoin ℚ ({(Real.sqrt 5 : ℂ)} : Set ℂ) ∧
              x' ∉ Set.range (algebraMap ℚ ℂ) ∧
              (y' + 1 / 2).re = 0 := by
  sorry

end OMA.S_mo_489805
