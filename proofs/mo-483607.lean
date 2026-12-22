import OMAStatements.S_mo_483607
import Mathlib

namespace OMA.MO483607

open OMA.S_mo_483607

open OMA.S_mo_483607

theorem main' : 
    ∀ (z : UpperHalfPlane) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ),
    0 < z.im ∧ 0 < (g • z).im
    := by
  intro z g
  exact ⟨z.im_pos, (g • z).im_pos⟩

end OMA.MO483607

theorem OMA.solution : type_of% @OMA.S_mo_483607.main := by
  exact OMA.MO483607.main'
