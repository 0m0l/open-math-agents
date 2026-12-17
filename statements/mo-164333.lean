import Mathlib

/-!
# Automorphisms of profinite groups

Source: https://mathoverflow.net/questions/164333

There need not be an automorphism of the prescribed order. The free pro-2
group on one generator is the additive group of the 2-adic integers, and
it has no continuous automorphism of order three.
-/

namespace OMA.S_mo_164333

theorem main :
    ∀ (f : ℤ_[2] ≃+ ℤ_[2]), Continuous f →
      (∀ x, f (f (f x)) = x) → ∀ x, f x = x := by
  sorry

end OMA.S_mo_164333
