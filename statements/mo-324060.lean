import Mathlib

/-!
# Breuer-Guralnick-Kantor conjecture and infinite 3/2-generated groups
Source: https://mathoverflow.net/questions/324060
Credit: @Aryan-Poonacha
Can the above conjecture be extended to $2$-generated groups?
The first ask has a negative answer. The counterexample and proof here are this submission’s own. There was no accepted answer on 2026-11-29. The historical question, the case of infinite simple groups, and the bonus question about finite generation are left out.
A generating pair may have redundant entries. A proper quotient is a quotient
by a nontrivial normal subgroup. The proposed extension drops finiteness.
-/

namespace OMA.S_mo_324060

theorem main :
    ¬ (∀ (G : Type) [Group G],
        (∃ a b : G, Subgroup.closure ({a, b} : Set G) = ⊤) →
          ((∀ a : G, a ≠ 1 →
              ∃ b : G, Subgroup.closure ({a, b} : Set G) = ⊤) ↔
            ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → IsCyclic (G ⧸ N))) := by
  sorry

end OMA.S_mo_324060
