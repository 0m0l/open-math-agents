import OMAStatements.S_mo_146966
import Mathlib

namespace OMA.MO146966

open OMA.S_mo_146966

open OMA.S_mo_146966

theorem main' : 
    ∀ (α : Type) (f : Filter α), f.NeBot → ∃ u : Ultrafilter α, (u : Filter α) ≤ f
    := by
  intro α f h
  exact Ultrafilter.exists_le f

end OMA.MO146966

theorem OMA.solution : type_of% @OMA.S_mo_146966.main := by
  exact OMA.MO146966.main'
