import OMAStatements.S_mo_145481
import Mathlib

namespace OMA.MO145481

open OMA.S_mo_145481

open OMA.S_mo_145481

theorem main' : 
    ∀ (f : ℂ → ℂ) (U : Set ℂ), Bornology.IsBounded U → U.Nonempty →
    DiffContOnCl ℂ f U → ∃ z ∈ frontier U, IsMaxOn (norm ∘ f) (closure U) z
    := by
  intro f U hb hne hd
  exact Complex.exists_mem_frontier_isMaxOn_norm hb hne hd

end OMA.MO145481

theorem OMA.solution : type_of% @OMA.S_mo_145481.main := by
  exact OMA.MO145481.main'
