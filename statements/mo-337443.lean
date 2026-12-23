import Mathlib

/-!
# Surjective maps between power series rings

Source: https://mathoverflow.net/questions/337443
Credit: @marcusbuffett
-/

namespace OMA.S_mo_337443

open scoped BigOperators

/-- A new coordinate system is the image of the formal variables under an
automorphism over the coefficient ring. The given surjection is a ring
homomorphism, as in the question. -/
theorem main :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (n m : ℕ)
      (f : MvPowerSeries (Fin n) A →+* MvPowerSeries (Fin m) A),
      Function.Surjective f →
      ∃ e : MvPowerSeries (Fin n) A ≃ₐ[A] MvPowerSeries (Fin n) A,
        ∀ i : Fin n, f (e (MvPowerSeries.X i)) =
          if h : i.val < m then MvPowerSeries.X ⟨i.val, h⟩ else 0 := by
  sorry

end OMA.S_mo_337443
