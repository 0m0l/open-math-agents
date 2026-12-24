import Mathlib

/-!
Source: https://mathoverflow.net/questions/176506
Credit: @Kay0k1

Character kernels in unital complex group C-star algebras: the quotient is algebraically isomorphic to the complex numbers, with the isomorphism evaluated explicitly. This reduces the character case to the scalar algebra; the analytic UCT itself is not formalized.
-/

namespace OMA.S_mo_176506

theorem main :
  ∀ (A : Type) [Ring A] [Algebra ℂ A] (χ : A →ₐ[ℂ] ℂ),
    ∃ e : (A ⧸ RingHom.ker χ) ≃ₐ[ℂ] ℂ,
      ∀ a, e (Ideal.Quotient.mk (RingHom.ker χ) a) = χ a := by
  sorry

end OMA.S_mo_176506
