import Mathlib

/-!
Source: https://mathoverflow.net/questions/313695
Credit: @Kay0k1

Algebraic concordance obstruction for genus-one Seifert matrices: a primitive metabolizer vector forces the negative determinant of the symmetrization to be a square (indeed an odd square). The geometric implication from sliceness is not formalized.
-/

namespace OMA.S_mo_313695

theorem main :
  ∀ a b c x y : ℤ, IsCoprime x y →
    a*x^2 + (2*b+1)*x*y + c*y^2 = 0 →
    ∃ k : ℤ, (2*b+1)^2 - 4*a*c = k^2 := by
  sorry

end OMA.S_mo_313695
