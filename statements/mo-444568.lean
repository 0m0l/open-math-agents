import Mathlib

namespace OMA.S_mo_444568

theorem main :
    ∀ (N G : Type) [Group N] [Group G] (ι : N →* G) (π : G →* Multiplicative ℤ),
      Function.Injective ι →
      Function.Surjective π →
      MonoidHom.ker π = MonoidHom.range ι →
      ∃ (φ : Multiplicative ℤ →* MulAut N),
        Nonempty (G ≃* SemidirectProduct N (Multiplicative ℤ) φ) := by
  sorry

end OMA.S_mo_444568
