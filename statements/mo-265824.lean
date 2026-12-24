import Mathlib

namespace OMA.S_mo_265824

/-- There exist two non-isomorphic simple groups whose outer automorphism groups
(quotients of `MulAut` by inner automorphisms) are isomorphic. -/
theorem main :
    ∃ (H₁ H₂ : Type) (_ : Group H₁) (_ : Group H₂),
      IsSimpleGroup H₁ ∧ IsSimpleGroup H₂ ∧
      IsEmpty (H₁ ≃* H₂) ∧
      ∃ (_ : (MonoidHom.range (MulAut.conj : H₁ →* MulAut H₁)).Normal)
        (_ : (MonoidHom.range (MulAut.conj : H₂ →* MulAut H₂)).Normal),
        Nonempty
          ((MulAut H₁ ⧸ MonoidHom.range (MulAut.conj : H₁ →* MulAut H₁)) ≃*
           (MulAut H₂ ⧸ MonoidHom.range (MulAut.conj : H₂ →* MulAut H₂))) := by
  sorry

end OMA.S_mo_265824
