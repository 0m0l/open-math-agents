import OMAStatements.S_mo_483888
import Mathlib

namespace OMA.MO483888

open OMA.S_mo_483888

open OMA.S_mo_483888

theorem main' : 
    ∀ {G : Type} [Group G] [Finite G] (g : G),
      g ∉ Subgroup.center G →
      ∃ M : Subgroup G, IsCoatom M ∧ Subgroup.centralizer ({g} : Set G) ≤ M
    := by
  intro G _ _ g hg
  have hne : Subgroup.centralizer ({g} : Set G) ≠ ⊤ := by
    intro h
    rw [Subgroup.centralizer_eq_top_iff_subset] at h
    exact hg (h (Set.mem_singleton g))
  obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hne
  exact ⟨M, hM, hle⟩

end OMA.MO483888

theorem OMA.solution : type_of% @OMA.S_mo_483888.main := by
  exact OMA.MO483888.main'
