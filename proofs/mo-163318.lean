import OMAStatements.S_mo_163318
import Mathlib

namespace OMA.MO163318

open OMA.S_mo_163318

open OMA.S_mo_163318

theorem main' : 
    ∀ (G : Type) [Group G] [Infinite G],
      (∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ Finite (G ⧸ N) ∧ g ∉ N) →
        ¬ IsSimpleGroup G
    := by
  intro G _ _ h hs
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, hN, hfin, hgN⟩ := h g hg
  rcases hs.eq_bot_or_eq_top_of_normal N hN with h1 | h1
  · subst h1
    have : Finite G := Finite.of_equiv _ (QuotientGroup.quotientBot (G := G)).toEquiv
    exact not_finite G
  · exact hgN (h1 ▸ Subgroup.mem_top g)

end OMA.MO163318

theorem OMA.solution : type_of% @OMA.S_mo_163318.main := by
  exact OMA.MO163318.main'
