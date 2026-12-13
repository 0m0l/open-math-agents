import Mathlib

/-!
# Every Sylow subgroup of a finite cyclic group is cyclic

The question recalls Vogel's theorem: a (not necessarily finite) `G`-Moore space with homology `A` in
one degree exists exactly when every Sylow subgroup of `G` is cyclic, and says the author is only
interested in finite cyclic groups `G`. Formalized here: the fact that puts that case under Vogel's
condition: in a finite cyclic group every Sylow `p`-subgroup is cyclic.

Source: https://mathoverflow.net/questions/504762
-/

namespace OMA.S_mo_504762

theorem main : ∀ (G : Type) [Group G] [Finite G] [IsCyclic G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
    IsCyclic (P : Subgroup G) := by
  sorry

end OMA.S_mo_504762
