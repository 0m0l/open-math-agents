import Mathlib

/-!
Source: https://mathoverflow.net/questions/141515
Credit: @Kay0k1

Geometric fiber of the atlas of a finite constant group quotient stack. For any action, lifts of an orbit point with a chosen arrow to x are in bijection with the group, even at stabilizers. No Zariski local existence claim for arbitrary stacks.
-/

namespace OMA.S_mo_141515

theorem main : ∀ {G X : Type} [Group G] [Fintype G] [MulAction G X] (x : X),
    Nonempty ({p : X × G // p.2 • p.1 = x} ≃ G) ∧
    ∃ p : X × G, p.2 • p.1 = x := by
  sorry

end OMA.S_mo_141515
