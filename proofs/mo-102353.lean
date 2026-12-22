import OMAStatements.S_mo_102353
import Mathlib

namespace OMA.MO102353

open OMA.S_mo_102353

open OMA.S_mo_102353

theorem main' : 
    ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    Nat.card H ∣ Nat.card G
    := by
  intro G _ _ H
  exact Subgroup.card_subgroup_dvd_card H

end OMA.MO102353

theorem OMA.solution : type_of% @OMA.S_mo_102353.main := by
  exact OMA.MO102353.main'
