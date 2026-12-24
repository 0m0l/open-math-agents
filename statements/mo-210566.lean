import Mathlib

namespace OMA.S_mo_210566

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k],
    ∃ g : MvPolynomial (Fin 4) k,
      g.IsHomogeneous 3 ∧
      Irreducible g ∧
      ∀ (d : ℕ) (f : MvPolynomial (Fin 4) k),
        1 ≤ d → f.IsHomogeneous d →
        ∃ p : Fin 4 → k, p ≠ 0 ∧
          MvPolynomial.eval p f = 0 ∧
          MvPolynomial.eval p g = 0 ∧
          ∀ i : Fin 4, MvPolynomial.eval p (MvPolynomial.pderiv i g) = 0 := by
  sorry

end OMA.S_mo_210566
