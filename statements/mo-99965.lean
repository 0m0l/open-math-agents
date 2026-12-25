import Mathlib

/-!
Source: https://mathoverflow.net/questions/99965
Credit: @Kay0k1

Rank-one torsion obstruction: any faithful Galois action by scalars on a cyclic module over a commutative ring forces an abelian group. No construction in higher rank.
-/

namespace OMA.S_mo_99965

theorem main :
  ∀ (G R : Type) [Group G] [CommRing R] (ρ : G → R → R),
    Function.Injective ρ → (∀ g h x, ρ (g*h) x = ρ g (ρ h x)) →
    (∀ g r x, ρ g (r*x) = r * ρ g x) → ∀ g h : G, g*h = h*g := by
  sorry

end OMA.S_mo_99965
