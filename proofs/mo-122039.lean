import OMAStatements.S_mo_122039
import Mathlib

namespace OMA.MO122039

open OMA.S_mo_122039

open OMA.S_mo_122039

theorem main' : 
    ∀ (G : Type) [Group G] (a g : G),
    g ∈ Subgroup.zpowers a ↔ ∃ k : ℤ, a ^ k = g
    := by
  intro G _ a g
  exact Subgroup.mem_zpowers_iff

end OMA.MO122039

theorem OMA.solution : type_of% @OMA.S_mo_122039.main := by
  exact OMA.MO122039.main'
