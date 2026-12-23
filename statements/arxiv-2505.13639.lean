import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# A copy of ℤ² ∗ ℤ in SL₃(ℤ)

Source: https://arxiv.org/abs/2505.13639, Douba–Kubrak–Tsouvalas,
the paragraph following Corollary 3. This asks about the integral special
linear group, unlike the established result for nonarchimedean lattices.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2505_13639

/-- The factors are the rank-two free abelian group and the infinite cyclic
group. The multiplicative wrappers apply only to those additive factors. -/
theorem main :
    ∃ f : Monoid.Coprod (Multiplicative (ℤ × ℤ)) (Multiplicative ℤ) →*
        Matrix.SpecialLinearGroup (Fin 3) ℤ,
      Function.Injective f := by
  sorry

end OMA.S_arxiv_2505_13639
