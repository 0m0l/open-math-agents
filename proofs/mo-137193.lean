import OMAStatements.S_mo_137193
import Mathlib

namespace OMA.MO137193

open OMA.S_mo_137193

open OMA.S_mo_137193

theorem main' : 
    ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ n : ℕ, ContDiff ℂ (n : WithTop ℕ∞) f
    := by
  intro f hf n
  exact hf.contDiff

end OMA.MO137193

theorem OMA.solution : type_of% @OMA.S_mo_137193.main := by
  exact OMA.MO137193.main'
