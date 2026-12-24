import Mathlib

namespace OMA.S_mo_365980

/-- Given a short exact sequence of groups `1 → N → E → G → 1`, conjugation in `E`
induces a unique group homomorphism `G →* MulAut (Abelianization N)` (the `G`-module
structure on `N^ab` induced by the outer representation `G → Out(N)`). -/
theorem main :
    ∀ (N E G : Type) [Group N] [Group E] [Group G]
      (i : N →* E) (p : E →* G),
      Function.Injective i →
      Function.Surjective p →
      i.range = p.ker →
      ∃! ρ : G →* MulAut (Abelianization N),
        ∀ (e : E) (n n' : N),
          i n' = e * i n * e⁻¹ →
          ρ (p e) (Abelianization.of n) = Abelianization.of n' := by
  sorry

end OMA.S_mo_365980
