import Mathlib

/-!
# Hp-subgroup of a non-abelian p-group is cyclic only in the exponent p case (p odd)
Source: https://mathoverflow.net/questions/277367
The asker wants necessary conditions on a finite non-abelian p-group G for the subgroup
H_p(G) = <x in G : |x| != p> to be cyclic. The claim below answers this completely for odd p:
H_p(G) is cyclic if and only if G has exponent p (so that H_p(G) is trivial).
-/

namespace OMA.S_mo_277367

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type) [Group G] [Finite G],
    IsPGroup p G → (∃ a b : G, a * b ≠ b * a) →
    (IsCyclic (Subgroup.closure {x : G | orderOf x ≠ p}) ↔ ∀ x : G, x ^ p = 1) := by
  sorry

end OMA.S_mo_277367
