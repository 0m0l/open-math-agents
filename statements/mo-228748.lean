import Mathlib

/-!
Source: https://mathoverflow.net/questions/228748
Credit: @Kay0k1

Invisible odd-primary summand obstruction in the additive model of mod-two cohomology. Restriction from a sum with Z/3 is bijective on maps into every exponent-two group, whereas inclusion is not surjective. Not a construction of spectra.
-/

namespace OMA.S_mo_228748

theorem main :
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B], (∀ b : B, b + b = 0) →
    Function.Bijective (fun f : (A × ZMod 3) →+ B => f.comp (AddMonoidHom.inl A (ZMod 3))) ∧
    ¬ Function.Surjective (AddMonoidHom.inl A (ZMod 3)) := by
  sorry

end OMA.S_mo_228748
