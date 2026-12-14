import Mathlib

/-!
# Self-extensions under restriction to a finite-index subgroup

H. Ali, MathOverflow, https://mathoverflow.net/questions/416063

The author's clarification quantifies both Ext-vanishing conditions over all positive degrees.
-/

namespace OMA.S_mo_416063

open CategoryTheory

universe u v w

theorem main :
    ∀ (R : Type u) [CommRing R] (G : Type v) [Group G]
      (H : Subgroup G) [H.FiniteIndex] [IsNoetherianRing (MonoidAlgebra R G)]
      (X : ModuleCat.{max u v w} (MonoidAlgebra R G))
      [Module.Finite (MonoidAlgebra R G) X],
      (∀ i : ℕ, 1 ≤ i → Subsingleton (Abelian.Ext X X i)) →
      let Y := (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom R H.subtype)).obj X
      ∀ i : ℕ, 1 ≤ i → Subsingleton (Abelian.Ext Y Y i) := by
  sorry

end OMA.S_mo_416063

