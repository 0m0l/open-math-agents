import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
The first question asks for information about H₁ with any coefficients.
In every positive genus the integral H₁ has a canonical quotient of
order two and H₁ with mod-two coefficients is nonzero. This does not
decide finiteness of the whole abelianization.

Use G for the Goeritz group, O for Out(F_g), and action for the
surjection in the question. The action rho of O on the abelianized
handlebody group ℤ^g is onto by Nielsen's theorem: permutations,
inverting one generator and multiplying a generator by another lift
the standard generators of GL_g(ℤ). Inner automorphisms act trivially.
The determinant character on G descends to the integral H₁, here
realized as the abelianization. It takes all values in ℤˣ = {1,-1};
we also exhibit a class outside twice the abelianization. By the
universal coefficient theorem its mod-two reduction is nonzero.
-/
namespace OMA.S_mo_497035
open Matrix

theorem main :
    ∀ {G O : Type} [Group G] [Group O] {g : ℕ} (action : G →* O)
      (rho : O →* GeneralLinearGroup (Fin (g+1)) ℤ),
    Function.Surjective action → Function.Surjective rho →
      ∃ χ : Abelianization G →* ℤˣ,
        (∀ x, χ (Abelianization.of x) = GeneralLinearGroup.det (rho (action x))) ∧
        Function.Surjective χ ∧
        ∃ c : Abelianization G, χ c = -1 ∧ ∀ y, y * y ≠ c := by
  sorry

end OMA.S_mo_497035
