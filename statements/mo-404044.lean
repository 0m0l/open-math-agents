import Mathlib

namespace OMA.S_mo_404044

theorem main :
    ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (I J : Ideal A),
      ∃ (M : Ideal (reesAlgebra I)),
        (∀ p : reesAlgebra I, p ∈ M ↔ ∀ k : ℕ, p.1.coeff k ∈ I ^ k * J) ∧
        Submodule.FG M := by
  sorry

end OMA.S_mo_404044
