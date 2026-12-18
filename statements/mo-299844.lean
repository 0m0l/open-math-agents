import Mathlib

/-!
MathOverflow #299844:
Is there a subalgebra of U(sl_4) isomorphic to U(sp_2)?
More generally, for every n >= 1, is there a subalgebra of U(sl_{2n})
isomorphic to U(sp_n)?
-/

namespace OMA.S_mo_299844

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ
        (LieAlgebra.SpecialLinear.sl (Fin n ⊕ Fin n) ℂ)),
        Nonempty (UniversalEnvelopingAlgebra ℂ
          (LieAlgebra.Symplectic.sp (Fin n) ℂ) ≃ₐ[ℂ] S) := by
  sorry

end OMA.S_mo_299844
