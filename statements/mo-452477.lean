import Mathlib

/-!
# Evaluation of a certain area

Source: https://mathoverflow.net/questions/452477

The question asks for the area of the region where `|L₁ L₂ F²| ≤ 1` for two independent
real linear forms and a positive definite binary quadratic form. It singles out
`L₁(x,y) = y`, `L₂(x,y) = x + 7y`, and `F(x,y) = x² + xy + 7y²`.

The asker's reference point is the elliptic-integral evaluation of the area for
`|L₁ L₂ F| ≤ 1` (Bean, https://www.jstor.org/stable/2153771, and Xiao,
https://doi.org/10.5802/jtnb.1083). The analogue here is a closed form in terms of
Gamma and the ordinary Gauss hypergeometric function. The cited quartic evaluations
and the diagonal-form evaluation of Stewart and Xiao (https://arxiv.org/abs/1605.03427)
do not give this sextic formula. We found no published statement of this evaluation.

In the coordinates of the two linear forms, the quadratic has coefficients
`a, 2b, c`. The proof uses `D = √a √c` and `ρ = b / D`. The two hypergeometric
arguments are `(1 - ρ) / 2` and `(1 + ρ) / 2`, with parameters `2/3, 2/3; 7/6`.
The statement uses the product of the two linear maps as a coordinate equivalence,
`QuadraticForm.PosDef` for positive definiteness, and Lebesgue volume for the area.
The second equality spells out the requested example and its two arguments,
`27/28` and `1/28`.
-/

namespace OMA.S_mo_452477

open MeasureTheory

/-- Ordinary Gauss hypergeometric function used in the area formula. -/
noncomputable def areaHypergeom (z : ℝ) : ℝ :=
  ordinaryHypergeometric (2 / 3 : ℝ) (2 / 3) (7 / 6) z

theorem main :
    (∀ (L₁ L₂ : (ℝ × ℝ) →ₗ[ℝ] ℝ) (F : QuadraticForm ℝ (ℝ × ℝ))
        (hL : Function.Bijective (L₁.prod L₂)) (_ : F.PosDef),
      let L := LinearEquiv.ofBijective (L₁.prod L₂) hL
      let a := F (L.symm (1, 0))
      let c := F (L.symm (0, 1))
      let b := (F (L.symm (1, 1)) - a - c) / 2
      let D := Real.sqrt a * Real.sqrt c
      let ρ := b / D
      volume {p : ℝ × ℝ | |L₁ p * L₂ p * (F p) ^ 2| ≤ 1} =
        ENNReal.ofReal (|(L.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det| *
          D ^ (-2 / 3 : ℝ) * (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
          (areaHypergeom ((1 - ρ) / 2) + areaHypergeom ((1 + ρ) / 2)))) ∧
    volume {p : ℝ × ℝ | |p.2 * (p.1 + 7 * p.2) *
        (p.1 ^ 2 + p.1 * p.2 + 7 * p.2 ^ 2) ^ 2| ≤ 1} =
      ENNReal.ofReal ((7 : ℝ) ^ (-2 / 3 : ℝ) *
        (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
        (areaHypergeom (27 / 28) + areaHypergeom (1 / 28))) := by
  sorry

end OMA.S_mo_452477
