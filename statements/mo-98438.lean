import Mathlib

/-!
# Does there exist a curve of degree 11 having 15 triple points?

Source: https://mathoverflow.net/questions/98438
Credit: @petepp2

Does there exist an irreducible curve of degree `11` in the complex projective plane with `15`
triple points? (Such a curve would be rational by the genus formula
`(d-1)(d-2)/2 - 15 · 3 = 0`.)

The curve is the zero set of an irreducible homogeneous polynomial `F` of degree `11` in three
variables. A point (a nonzero vector, up to scaling) has multiplicity at least three when all
second partial derivatives of `F` vanish there (by Euler's formula the lower derivatives and
`F` then vanish too). We state the positive answer with `15` pairwise distinct projective points.
-/

namespace OMA.S_mo_98438

open MvPolynomial

/-- MathOverflow 98438: an irreducible plane curve of degree `11` with `15` triple points exists. -/
theorem main : ∃ F : MvPolynomial (Fin 3) ℂ, F.IsHomogeneous 11 ∧ Irreducible F ∧
    ∃ P : Fin 15 → (Fin 3 → ℂ), (∀ i, P i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ c : ℂ, P i ≠ c • P j) ∧
      ∀ i a b, eval (P i) (pderiv a (pderiv b F)) = 0 := by
  sorry

end OMA.S_mo_98438
